#!/usr/bin/env python3
"""Cross-shard reuse inside a full-gate wave (.github/workflows/full-gate.yml, repository variable
FULL_GATE_SHARD_REUSE; plan step 1.8 of #1290).

The planner gives each shard of a wave some of the wave's sinks with all their imports from the
same wave, so a module several shards need is built in each of them (the weekly cold run
47502225397: 44.9 of 94.8 runner-hours; run 47891528793: 4.5 of 5.65). With reuse, the first
shard to start such a shared module announces it, builds it and sends it to the others; they wait
for it instead of building it. All of it goes through the run's artifacts, with the artifact
service the upload/download actions use (ACTIONS_RUNTIME_TOKEN and ACTIONS_RESULTS_URL, exported
by .github/actions/runtime-env); the artifacts expire after a day:
  * `xs-w<W>-s<K>-start-<M>` (empty): shard K started building M. The scheduler
    (scripts/lake-serial-build.py --peer-dir PEER) writes PEER/start/<M>; this agent uploads it.
  * `xs-w<W>-s<K>-b<n>-c<shards>`: a tar of `lake cache stage` outputs of modules shard K built
    (PEER/built/<M>, each packed alone with `lake build +M:ltar`) for the listed shards, with
    modules.tsv (module, input hash).
The agent polls the run's artifact list every POLL_S seconds: another shard's start of a shared
module becomes PEER/started/<M> (the time it was first seen), and every batch tagged with this
shard is downloaded; each of its modules this shard has neither started nor restored is claimed
(PEER/claim/<M>: the scheduler takes the same claim before it starts a shared module, so a module
is never both built here and replaced by the other copy), unstaged into the Lake cache
(scripts/lake-unstage.py --list: this shard's stage leaves it to the builder's) and marked
PEER/ready/<M>. The lowest-numbered shard that needs a module may start it at once; the others
first wait --peer-grace seconds for an announcement (shards that reach a module together then
build it once). Nothing here is needed for correctness: whatever does not arrive in time is built.

usage: shard-reuse.py plan PLAN.json WAVE SHARD PEER   (exit 1: nothing shared with this shard)
       shard-reuse.py run PEER --wave W --shard K --list UNSTAGED
                      (until PEER/stop exists; then the remaining built modules are sent)
Any failure of the agent writes PEER/off, which ends the scheduler's waiting.
"""
import argparse, base64, datetime, hashlib, importlib.util, json, os, pathlib, shutil, subprocess, sys, tarfile, tempfile, time, traceback, urllib.error, urllib.parse, urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[2]
SERVICE = "github.actions.results.api.v1.ArtifactService"
POLL_S = 5


def log(msg):
    print(time.strftime("%H:%M:%S ") + "reuse: " + msg, flush=True)


def plan(a):
    """PEER/shared.tsv: each module of this shard another shard of the wave also needs and that
    takes at least --min-secs recorded seconds (scripts/lake-module-peaks.tsv; 60 without a
    record), whether this shard is the lowest-numbered of them (1/0), and the other shards;
    PEER/wave.txt: every module of the wave. A cheaper module is built wherever it is needed: in
    run 47891528793, 95 of the 112 modules several shards built made 0.45 of the 4.5 duplicate
    runner-hours, and waiting for another shard's copy takes longer than building one of them."""
    spec = importlib.util.spec_from_file_location("lsb", ROOT / "scripts/lake-serial-build.py")
    lsb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lsb)
    prof = lsb.load_profile([ROOT / "scripts/lake-module-peaks.tsv"])
    waves = json.load(open(a.plan))["waves"]
    shards = [set(s["modules"]) for s in waves[a.wave - 1]]
    need = {}
    for i, ms in enumerate(shards):
        for m in ms:
            need.setdefault(m, []).append(i)
    shared = {m: need[m] for m in shards[a.shard]
              if len(need[m]) > 1 and prof.get(m, (0, 60.0))[1] >= a.min_secs}
    if not shared:
        log(f"wave {a.wave} shard {a.shard}: no module worth sharing with another shard")
        return 1
    peer = pathlib.Path(a.peer)
    peer.mkdir(parents=True, exist_ok=True)
    (peer / "shared.tsv").write_text("".join(
        f"{m}\t{int(n[0] == a.shard)}\t{' '.join(str(i) for i in n if i != a.shard)}\n"
        for m, n in sorted(shared.items())))
    (peer / "wave.txt").write_text("".join(m + "\n" for m in sorted(set().union(*shards))))
    log(f"wave {a.wave} shard {a.shard}: {len(shared)} of its {len(shards[a.shard])} modules are "
        f"shared with other shards, {sum(n[0] == a.shard for n in shared.values())} of them first here")
    return 0


class Artifacts:
    """The run's artifacts through the results service (the protocol of @actions/artifact)."""

    def __init__(self):
        self.token = os.environ["ACTIONS_RUNTIME_TOKEN"]
        url = urllib.parse.urlsplit(os.environ["ACTIONS_RESULTS_URL"])
        self.base = f"{url.scheme}://{url.netloc}/twirp/{SERVICE}/"
        claims = self.token.split(".")[1]
        claims = json.loads(base64.urlsafe_b64decode(claims + "=" * (-len(claims) % 4)))
        ids = [s.split(":") for s in claims["scp"].split(" ") if s.startswith("Actions.Results:")]
        self.ids = {"workflow_run_backend_id": ids[0][1], "workflow_job_run_backend_id": ids[0][2]}

    def call(self, method, body):
        data = json.dumps({**self.ids, **body}).encode()
        for attempt in range(5):
            req = urllib.request.Request(self.base + method, data=data, method="POST", headers={
                "Content-Type": "application/json", "Authorization": f"Bearer {self.token}"})
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    return json.load(r)
            except urllib.error.HTTPError as e:
                if e.code not in (429, 500, 502, 503, 504) or attempt == 4:
                    raise RuntimeError(f"{method}: HTTP {e.code} {e.read()[:300]!r}") from None
            except (urllib.error.URLError, TimeoutError):
                if attempt == 4:
                    raise
            time.sleep(5 * 2 ** attempt)

    def upload(self, name, path):
        expires = (datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=1))
        r = self.call("CreateArtifact", {"name": name, "version": 7, "mime_type": "application/x-tar",
                                         "expires_at": expires.strftime("%Y-%m-%dT%H:%M:%SZ")})
        if not r.get("ok"):
            raise RuntimeError(f"CreateArtifact {name}: {r}")
        # one Put Blob (up to 5000 MiB from API version 2019-12-12)
        subprocess.run(["curl", "-sS", "--fail", "--retry", "4", "--retry-all-errors", "-T", str(path),
                        "-H", "x-ms-blob-type: BlockBlob", "-H", "x-ms-version: 2020-04-08",
                        "-H", "Content-Type: application/x-tar", r["signed_upload_url"]],
                       check=True, stdout=subprocess.DEVNULL)
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        r = self.call("FinalizeArtifact", {"name": name, "size": str(path.stat().st_size),
                                           "hash": f"sha256:{h.hexdigest()}"})
        if not r.get("ok"):
            raise RuntimeError(f"FinalizeArtifact {name}: {r}")

    def listing(self):
        """{name: the backend ids of the job that uploaded it} of the run's artifacts."""
        out = {}
        for x in self.call("ListArtifacts", {}).get("artifacts", []):
            out[x["name"]] = {k: x.get(k) or x.get(c) for k, c in (
                ("workflow_run_backend_id", "workflowRunBackendId"),
                ("workflow_job_run_backend_id", "workflowJobRunBackendId"))}
        return out

    def download(self, name, ids, path):
        # signed for the uploading job's ids (as actions/download-artifact asks for them)
        url = self.call("GetSignedArtifactURL", {**ids, "name": name})["signed_url"]
        subprocess.run(["curl", "-sS", "--fail", "--retry", "4", "--retry-all-errors", "-o", str(path), url],
                       check=True)


def schema_line():
    """The Lake cache schema line (the first line of every mappings file) of this toolchain."""
    with tempfile.TemporaryDirectory() as d:
        src = pathlib.Path(d) / "schema.lean"
        src.write_text("import Lake\ndef main : IO Unit := "
                       "IO.println (Lean.toJson Lake.CacheMap.schemaVersion).compress\n")
        return subprocess.run(["lean", "--run", str(src)], check=True, capture_output=True,
                              text=True).stdout.strip()


def run(a):
    peer = pathlib.Path(a.peer)
    build = ROOT / ".lake/build"
    others = {}
    for line in (peer / "shared.tsv").read_text().splitlines():
        m, _, o = line.split("\t")
        others[m] = o.split()
    for d in ("start", "started", "built", "claim", "ready"):
        (peer / d).mkdir(exist_ok=True)
    work = peer / "work"
    work.mkdir(exist_ok=True)
    (work / "empty").touch()
    art = Artifacts()
    prefix, me = f"xs-w{a.wave}-", f"xs-w{a.wave}-s{a.shard}-"
    announced, sent, seen, nbatch = set(), set(), set(), 0
    stats = dict(starts=0, up_n=0, up_mb=0.0, up_s=0.0, down_n=0, down_mb=0.0, down_s=0.0, restored=0)
    header = None
    last_poll = 0.0
    try:
        while True:
            stopping = (peer / "stop").exists()
            # ---- announce the shared modules the scheduler started here
            for m in sorted(m for m in others if m not in announced and (peer / "start" / m).exists()):
                art.upload(f"{me}start-{m}", work / "empty")
                announced.add(m)
                stats["starts"] += 1
            # ---- send the shared modules built here to the other shards that need them
            new = sorted(m for m in others if m not in sent and (peer / "built" / m).exists())
            if new:
                header = header or schema_line()
                nbatch += 1
                send(art, new, others, header, build, work, f"{me}b{nbatch}", stats)
                sent.update(new)
                continue
            if stopping:
                break
            # ---- other shards' announcements and batches
            if time.time() - last_poll >= POLL_S:
                last_poll = time.time()
                listing = art.listing()
                for name in sorted(listing.keys() - seen):
                    seen.add(name)
                    if not name.startswith(prefix) or name.startswith(me):
                        continue
                    kind = name.split("-", 3)[3]
                    if kind.startswith("start-"):
                        m = kind[len("start-"):]
                        if m in others and not (peer / "started" / m).exists():
                            (peer / "started" / m).write_text(name.split("-")[2][1:])
                    elif a.shard in {int(x) for x in name.rsplit("-c", 1)[1].split(".")}:
                        fetch(art, name, listing[name], others, work, peer, a.list, stats)
            time.sleep(1)
    except BaseException:
        (peer / "off").touch()
        log("failed; the scheduler builds every module it still waits for:\n" + traceback.format_exc())
        return 1
    log(f"announced {stats['starts']} starts; sent {stats['up_n']} modules in {nbatch} batches "
        f"({stats['up_mb']:.0f} MiB, {stats['up_s']:.0f} s); restored {stats['restored']} of the "
        f"{stats['down_n']} modules downloaded ({stats['down_mb']:.0f} MiB, {stats['down_s']:.0f} s)")
    return 0


def send(art, new, others, header, build, work, name, stats):
    """Pack, stage and upload the modules `new` built here, for the shards that also need them."""
    t0 = time.time()
    r = subprocess.run(["lake", "build", *(f"+{m}:ltar" for m in new)], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"packing {' '.join(new)}:\n{r.stdout[-2000:]}")
    lines, manifest = [header], []
    for m in new:
        rel = pathlib.Path(*m.split("."))
        h = json.loads((build / "lib/lean" / rel.with_suffix(".trace")).read_text())["depHash"]
        ltar = (build / "ir" / rel.with_suffix(".ltar.hash")).read_text().strip() + ".ltar"
        lines.append(json.dumps([h, ltar], separators=(",", ":")))
        manifest.append(f"{m}\t{h}\n")
    stage = work / "out"
    shutil.rmtree(stage, ignore_errors=True)
    (work / "mappings.jsonl").write_text("\n".join(lines) + "\n")
    subprocess.run(["lake", "cache", "stage", str(work / "mappings.jsonl"), str(stage)],
                   cwd=ROOT, check=True, capture_output=True)
    (stage / "modules.tsv").write_text("".join(manifest))
    tar = work / "out.tar"
    with tarfile.open(tar, "w") as t:
        t.add(stage, arcname=".")
    name += "-c" + ".".join(sorted({c for m in new for c in others[m]}, key=int))
    art.upload(name, tar)
    mb = tar.stat().st_size / 2 ** 20
    stats["up_n"] += len(new); stats["up_mb"] += mb; stats["up_s"] += time.time() - t0
    log(f"sent {name}: {len(new)} modules, {mb:.0f} MiB, {time.time() - t0:.0f} s: {' '.join(new)}")
    shutil.rmtree(stage)
    tar.unlink()


def fetch(art, name, ids, others, work, peer, unstaged, stats):
    """Download one batch, claim the modules of it this shard has neither started nor restored,
    unstage those."""
    t0 = time.time()
    tar = work / "in.tar"
    art.download(name, ids, tar)
    d = work / "in"
    shutil.rmtree(d, ignore_errors=True)
    with tarfile.open(tar) as t:
        t.extractall(d, filter="data")
    mb = tar.stat().st_size / 2 ** 20
    tar.unlink()
    rows = [line.split("\t") for line in (d / "modules.tsv").read_text().splitlines()]
    lines = (d / "outputs.jsonl").read_text().splitlines()
    out = {json.loads(x)[0]: x for x in lines[1:] if x.strip()}
    take = []
    for m, h in rows:
        if m not in others:
            continue
        try:
            os.close(os.open(peer / "claim" / m, os.O_CREAT | os.O_EXCL | os.O_WRONLY))
        except FileExistsError:
            continue  # started here, or already restored
        take.append((m, h))
    try:
        if take:
            sel = work / "sel"
            shutil.rmtree(sel, ignore_errors=True)
            (sel / "s").mkdir(parents=True)
            keep = [lines[0]]
            for _, h in take:
                keep.append(out[h])
                f = json.loads(out[h])[1]
                os.link(d / f, sel / "s" / f)
            (sel / "s/outputs.jsonl").write_text("\n".join(keep) + "\n")
            subprocess.run([sys.executable, str(ROOT / "scripts/lake-unstage.py"), "--root", str(ROOT),
                            "--list", unstaged, str(sel)], cwd=ROOT, check=True, capture_output=True)
            shutil.rmtree(sel)
    finally:
        # also after a failure: the scheduler then finds the module out of date and builds it
        for m, _ in take:
            (peer / "ready" / m).touch()
    shutil.rmtree(d)
    stats["down_n"] += len(rows); stats["down_mb"] += mb; stats["down_s"] += time.time() - t0
    stats["restored"] += len(take)
    log(f"got {name}: {len(rows)} modules, {mb:.0f} MiB, {time.time() - t0:.0f} s; "
        f"unstaged {len(take)}: {' '.join(m for m, _ in take)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("plan")
    p.add_argument("plan")
    p.add_argument("wave", type=int)
    p.add_argument("shard", type=int)
    p.add_argument("peer")
    p.add_argument("--min-secs", type=float, default=10,
                   help="share only modules of at least this many recorded seconds")
    r = sub.add_parser("run")
    r.add_argument("peer")
    r.add_argument("--wave", type=int, required=True)
    r.add_argument("--shard", type=int, required=True)
    r.add_argument("--list", required=True, help="the job's unstaged mappings (fv-lean unstaged-list)")
    a = ap.parse_args()
    return plan(a) if a.cmd == "plan" else run(a)


if __name__ == "__main__":
    sys.exit(main())
