#!/usr/bin/env python3
"""Cross-shard reuse inside a full-gate wave (.github/workflows/full-gate.yml, repository variable
FULL_GATE_SHARD_REUSE; plan step 1.8 of #1290).

The planner gives each shard of a wave some of the wave's sinks with all their imports from the
same wave, so an import several shards need is built in each of them (the weekly cold run
47502225397: 44.9 of 94.8 runner-hours). With reuse, a module of the wave is owned by the
lowest-numbered shard that needs it. The owner announces each owned module that other shards need
as soon as it is built (the scheduler's PEER/built/<M>): this agent packs it (`lake build
+M:ltar`), stages it (`lake cache stage`) and uploads the staging directory as a tar artifact of
the run, `xs-w<W>-s<K>-<n>-c<shards that need some of it>`, through the artifact service the
upload/download actions use (ACTIONS_RUNTIME_TOKEN and ACTIONS_RESULTS_URL, exported by
.github/actions/runtime-env). A shard that needs a module another shard owns polls the run's
artifacts while it waits for one; it downloads the batches tagged with its index, claims each
module it still waits for (PEER/claim/<M>: the scheduler claims a module it starts building
itself, so a module is never both built here and replaced by the other copy) and unstages those
into the Lake cache (scripts/lake-unstage.py --list: the shard's own stage leaves them to the
owner's) and marks them PEER/ready/<M>; scripts/lake-serial-build.py --peer-dir restores them,
or builds a module itself once its wait is over. The artifacts expire after a day.

usage: shard-reuse.py plan PLAN.json WAVE SHARD PEER   (exit 1: nothing to share in this shard)
       shard-reuse.py run PEER --wave W --shard K --list UNSTAGED
                      (until PEER/stop exists; then the remaining built exports are sent)
Any failure of the agent writes PEER/off, which ends the scheduler's waiting.
"""
import argparse, base64, datetime, hashlib, json, os, pathlib, shutil, subprocess, sys, tarfile, tempfile, time, traceback, urllib.error, urllib.parse, urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[2]
SERVICE = "github.actions.results.api.v1.ArtifactService"
POLL_S = 15


def log(msg):
    print(time.strftime("%H:%M:%S ") + "reuse: " + msg, flush=True)


def plan(a):
    waves = json.load(open(a.plan))["waves"]
    shards = [set(s["modules"]) for s in waves[a.wave - 1]]
    owner, need = {}, {}
    for i, ms in enumerate(shards):
        for m in ms:
            owner.setdefault(m, i)
            need.setdefault(m, []).append(i)
    mine = shards[a.shard]
    exports = {m: [i for i in need[m] if i != a.shard] for m in mine
               if owner[m] == a.shard and len(need[m]) > 1}
    awaited = sorted(m for m in mine if owner[m] != a.shard)
    if not exports and not awaited:
        log(f"wave {a.wave} shard {a.shard}: no module shared with another shard")
        return 1
    peer = pathlib.Path(a.peer)
    peer.mkdir(parents=True, exist_ok=True)
    (peer / "await.txt").write_text("".join(m + "\n" for m in awaited))
    (peer / "exports.tsv").write_text("".join(f"{m}\t{' '.join(map(str, c))}\n"
                                              for m, c in sorted(exports.items())))
    (peer / "wave.txt").write_text("".join(m + "\n" for m in sorted(set().union(*shards))))
    log(f"wave {a.wave} shard {a.shard}: builds {len(exports)} modules other shards need, waits "
        f"for {len(awaited)} of its {len(mine)} modules from other shards")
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
    exports = {}
    for line in (peer / "exports.tsv").read_text().splitlines():
        m, c = line.split("\t")
        exports[m] = c.split()
    awaited = set((peer / "await.txt").read_text().split())
    work = peer / "work"
    work.mkdir(exist_ok=True)
    art = Artifacts()
    prefix = f"xs-w{a.wave}-"
    sent, seen, nbatch = set(), set(), 0
    stats = dict(up_n=0, up_mb=0.0, up_s=0.0, down_n=0, down_mb=0.0, down_s=0.0, restored=0)
    header = None
    last_poll = 0.0
    stopping = None
    try:
        while True:
            if stopping is None and (peer / "stop").exists():
                stopping = time.time()
            # ---- export the owned modules other shards need, as soon as they are built
            new = sorted(m for m in exports if m not in sent and (peer / "built" / m).exists())
            if new:
                t0 = time.time()
                header = header or schema_line()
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
                stage = work / f"out{nbatch}"
                (work / "mappings.jsonl").write_text("\n".join(lines) + "\n")
                subprocess.run(["lake", "cache", "stage", str(work / "mappings.jsonl"), str(stage)],
                               cwd=ROOT, check=True, capture_output=True)
                (stage / "modules.tsv").write_text("".join(manifest))
                tar = work / f"out{nbatch}.tar"
                with tarfile.open(tar, "w") as t:
                    t.add(stage, arcname=".")
                to = sorted({int(c) for m in new for c in exports[m]})
                name = f"{prefix}s{a.shard}-{nbatch}-c{'.'.join(map(str, to))}"
                art.upload(name, tar)
                mb = tar.stat().st_size / 2 ** 20
                stats["up_n"] += len(new); stats["up_mb"] += mb; stats["up_s"] += time.time() - t0
                log(f"sent {name}: {len(new)} modules, {mb:.0f} MiB, {time.time() - t0:.0f} s: {' '.join(new)}")
                sent.update(new)
                nbatch += 1
                shutil.rmtree(stage)
                tar.unlink()
                continue
            if stopping is not None:
                # the build is over: every module it built was sent above
                break
            # ---- fetch the other shards' batches while some awaited module is neither here nor
            # built here
            pending = {m for m in awaited
                       if not (peer / "ready" / m).exists() and not (peer / "claim" / m).exists()}
            if pending and time.time() - last_poll >= POLL_S:
                last_poll = time.time()
                listing = art.listing()
                for name in sorted(listing.keys() - seen):
                    seen.add(name)
                    parts = name.split("-")
                    # another shard's batch of this wave with a module for this one
                    if (name.startswith(prefix) and parts[2] != f"s{a.shard}"
                            and str(a.shard) in parts[-1][1:].split(".")):
                        fetch(art, name, listing[name], work, peer, awaited, a.list, stats)
            time.sleep(3)
    except BaseException:
        (peer / "off").touch()
        log("failed; the scheduler builds every module it still waits for:\n" + traceback.format_exc())
        return 1
    log(f"sent {stats['up_n']} modules in {nbatch} batches ({stats['up_mb']:.0f} MiB, {stats['up_s']:.0f} s); "
        f"restored {stats['restored']} of the {stats['down_n']} modules downloaded "
        f"({stats['down_mb']:.0f} MiB, {stats['down_s']:.0f} s)")
    return 0


def fetch(art, name, ids, work, peer, awaited, unstaged, stats):
    """Download one batch, claim the modules of it this shard still waits for, unstage them."""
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
        if m not in awaited or (peer / "ready" / m).exists():
            continue
        try:
            os.close(os.open(peer / "claim" / m, os.O_CREAT | os.O_EXCL | os.O_WRONLY))
        except FileExistsError:
            continue  # the scheduler started building it here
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
    r = sub.add_parser("run")
    r.add_argument("peer")
    r.add_argument("--wave", type=int, required=True)
    r.add_argument("--shard", type=int, required=True)
    r.add_argument("--list", required=True, help="the job's unstaged mappings (fv-lean unstaged-list)")
    a = ap.parse_args()
    return plan(a) if a.cmd == "plan" else run(a)


if __name__ == "__main__":
    sys.exit(main())
