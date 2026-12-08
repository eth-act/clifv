//! `cargo fv build|run|test|report`: see docs/USAGE.md.
use cargo_fv::config::{Config, Mode};
use cargo_fv::report::{BinCheckVerdict, BinaryCheck, Report, Status, UnitReport};
use cargo_fv::{TARGET, TOOLCHAIN};
use std::collections::HashSet;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

const USAGE: &str = "\
usage: cargo fv <build|run|test> [--opt | --opt-proven-only] [--no-fallback] [--trap-replaced] [--keep-temps]
                                [--panic-abort] [--members-only] [--no-binary-check] [--lean-link [--verified]]
                                [--lean-ld | --rust-lld] [--build-std] [--no-midval] [--exe-kind bin|test]
                                [cargo options] [-- args]
       cargo fv report [--functions] [--json] [--manifest-path PATH]
       cargo fv link-proof [--exe SUBSTR]… [--crate NAME] [--out DIR] [--lean FILE --module NAME]
                           [--entries a,b] [--prune] [--manifest-path PATH]

Builds for aarch64-unknown-linux-musl with rustc_codegen_cranelift; every function of every crate
compiled for the target (the workspace members and their dependencies; not std, which is
prebuilt unless --build-std, and not build scripts or proc macros, which run on the host) that
the Lean backend compiles runs the Lean backend's code, the rest keeps cg_clif's (fallback).
Executables run under qemu-aarch64-static. After a build the report is in target/fv-report.json
(`cargo fv report` prints it).

  --opt               run the Lean mid-end (all rules; nothing is reported verified)
  --opt-proven-only   run the Lean mid-end with the proven rules (E2E.backend_correct_opt_exe_cleanup;
                      i128-legalised functions E2E.backend_correct_legal_opt_cleanup)
  --members-only      only the workspace members go through the Lean backend; dependencies are
                      plain cg_clif (separate target dir). Single dependencies: FV_SKIP_DEPS=a,b
                      or [package.metadata.fv] / [workspace.metadata.fv] skip-deps = [\"a\"]
  --no-fallback       fail unless every function of every workspace member runs Lean code
                      (dependencies may keep fallbacks; the report lists them)
  --trap-replaced     overwrite cg_clif's code of every Lean-compiled function (members and
                      dependencies) with traps (proof that the tests run the Lean code; separate
                      target dir)
  --keep-temps        keep the per-codegen-unit work directories (target/fv/<mode>/tmp)
  --no-binary-check   skip the per-executable binary check (the executable's code, data,
                      symbols, code map and GOT slots checked against the proven program; the
                      theorem link-check names, e.g. E2E.ReturnPinExecBytes.binary_correct_exec_proven)
  --lean-link         the Lean linker writes the Lean-compiled code of every executable (L2b,
                      docs/research/lean-linker.md): placed as one region (`.text.fvlean`) and
                      compiled, relocated and written by `lake exe lean-link`
                      (Link.DeadCleanup.compileExe; with --opt-proven-only `lean-link --opt`,
                      Link.DeadCleanup.compileExeOpt: the same on the functions the mid-end
                      optimised), which names the theorems covering the executable (`coverage:`,
                      also in the report); outside the compiler's input conditions it falls back
                      to the bare Lean linker (no compiler theorem); implies --keep-temps;
                      separate target dir; not with --opt (unproven rules)
  --verified          (with --lean-link) fail closed: an executable whose Lean-compiled part is
                      outside the compiler's source domain (SrcScopeB) or input conditions
                      (InScopeIn) is a link error instead of the fallback, so every executable
                      written is covered by Link.DeadCleanup.compileExe_correct{,_peak,_source,
                      _source_peak} (with --opt-proven-only Link.DeadCleanup.compileExeOpt_correct{…});
                      separate target dir
  --lean-ld           link every executable with the Lean static linker `lake exe lean-ld`
                      (Link.Ld.link) instead of rust-lld (rust-lld when lean-ld rejects the
                      inputs, reported); the default with --lean-link, whose totality theorem
                      on lean-ld's output (Link.DeadCleanup.compileExe_total_ld) needs no check
                      of the linker's output; separate target dir
  --rust-lld          (with --lean-link) link with rust-lld instead of lean-ld
                      With --lean-link or --lean-ld a missing lean-link, lean-ld (unless
                      --rust-lld) or link-check (unless --no-binary-check) is an error
  --panic-abort       build with -Cpanic=abort -Zpanic-abort-tests (default: panic=unwind, as cargo;
                      separate target dir)
  --build-std         compile the standard library (std, core, alloc, panic_unwind/panic_abort and
                      their dependencies) like a dependency (cargo -Zbuild-std), from the sources
                      scripts/build-cg-clif.sh prepares (target/cg_clif/std-src; FV_STD_SRC
                      overrides); compiler_builtins stays on LLVM and musl libc prebuilt; the
                      report counts the std crates separately; separate target dir
  --no-midval         turn the mid-end validator (#1119) off. It is on by default in plain mode and
                      with --lean-link --verified (--midval asks for it and fails elsewhere): a
                      function cg_clif optimised (opt_level not none in its dump's header, e.g.
                      --release) is compiled from Cranelift's optimised dump when lean-backend
                      decides Opt.MidVal.checkCertC on the pair and the theorem composes (an
                      E2E.backend_correct_midval_* theorem, about the unoptimised .unopt.clif),
                      else from the .unopt.clif exactly as without it; a build whose dumps say
                      opt_level=none is the same either way. The binary check stays: link-check
                      re-decides every pair (Link.midPairB) and names the theorem through the
                      validator (…_mid), about the unoptimised dumps' program. --no-midval:
                      separate target dir
  --exe-kind KIND     only the executables of this kind (bin: binaries; test: test harnesses) get
                      the region (--lean-link) and the binary check; the build's other
                      executables are linked from their objects alone (cg_clif's code with
                      --lean-link; do not run them) and printed as `deferred`. For one cargo
                      target per job: `cargo test --test T` builds the package's binaries too,
                      and a second build of the same command with `--no-run --exe-kind bin`
                      checks them (the CI deps line); separate cargo fv stamp (changing it
                      rebuilds every target crate)
  --functions         (report) list every function with its status and reason
  --json              (report) print target/fv-report.json

FV_FN_TIME_LIMIT=N: watchdog on one function's lean-backend run, in seconds (default 7200; 0 or
off: none). A function over it fails the build with its name (never a fallback: what is verified
must not depend on the machine's load); skip it with [package.metadata.fv] skip = [\"…\"] or
FV_SKIP, or report it.

FV_BACKEND_SERVE=0: one lean-backend process per function instead of the default long-lived
`lean-backend --serve` workers (the same runs without the process start). FV_SERVE_RETIRE_MB=N
(default 1024): the idle workers of one fv-rustc process hold at most N MiB of peak RSS
together; the oldest are stopped beyond it.

`cargo fv link-proof` (after a build with --keep-temps): the input of the crate-level linking
theorem for one executable's Lean-compiled functions, checked by `lake exe link-check`
(docs/contracts/e2e.md, \"Crate-level instance\"; `cargo fv link-proof --help`).";

fn die(msg: &str) -> ! {
    eprintln!("cargo fv: {msg}");
    std::process::exit(2)
}

fn which_tool(toolchain: &str, tool: &str) -> PathBuf {
    let out = Command::new("rustup")
        .args(["which", "--toolchain", toolchain, tool])
        .output()
        .unwrap_or_else(|e| die(&format!("rustup: {e}")));
    if !out.status.success() {
        die(&format!(
            "toolchain {toolchain} not found ({}); install it with\n  rustup toolchain install {toolchain} --component rustc-codegen-cranelift-preview --target {TARGET}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
}

fn capture(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| die(&format!("{:?}: {e}", cmd.get_program())));
    if !out.status.success() {
        die(&format!("{:?} failed: {}", cmd, String::from_utf8_lossy(&out.stderr).trim()));
    }
    String::from_utf8_lossy(&out.stdout).into_owned()
}

struct Meta {
    /// Manifest directories of the workspace members.
    members: Vec<PathBuf>,
    target: PathBuf,
    /// `[package.metadata.fv] skip = [...]`: (manifest dir, pattern).
    skip: Vec<(PathBuf, String)>,
    /// `[package.metadata.fv] skip-deps` of the members and `[workspace.metadata.fv] skip-deps`.
    skip_deps: Vec<String>,
}

fn str_list(v: &serde_json::Value) -> impl Iterator<Item = String> + '_ {
    v.as_array().into_iter().flatten().filter_map(|x| x.as_str().map(String::from))
}

/// `cargo metadata --no-deps`.
fn metadata(cargo: &Path, toolchain: &str, manifest: Option<&str>) -> Meta {
    let mut cmd = Command::new(cargo);
    cmd.env("RUSTUP_TOOLCHAIN", toolchain).args(["metadata", "--format-version", "1", "--no-deps"]);
    if let Some(m) = manifest {
        cmd.args(["--manifest-path", m]);
    }
    let v: serde_json::Value =
        serde_json::from_str(&capture(&mut cmd)).unwrap_or_else(|e| die(&format!("cargo metadata: {e}")));
    let ids: HashSet<String> = v["workspace_members"]
        .as_array()
        .map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect())
        .unwrap_or_default();
    let mut members = Vec::new();
    let mut skip = Vec::new();
    let mut skip_deps: Vec<String> = str_list(&v["metadata"]["fv"]["skip-deps"]).collect();
    for p in v["packages"].as_array().into_iter().flatten() {
        if ids.contains(p["id"].as_str().unwrap_or("")) {
            if let Some(m) = p["manifest_path"].as_str() {
                let d = Path::new(m).parent().unwrap_or(Path::new("/")).to_path_buf();
                let d = d.canonicalize().unwrap_or(d);
                for pat in str_list(&p["metadata"]["fv"]["skip"]) {
                    skip.push((d.clone(), pat));
                }
                skip_deps.extend(str_list(&p["metadata"]["fv"]["skip-deps"]));
                members.push(d);
            }
        }
    }
    let target = PathBuf::from(v["target_directory"].as_str().unwrap_or_else(|| die("cargo metadata: no target_directory")));
    skip_deps.sort();
    skip_deps.dedup();
    Meta { members, target, skip, skip_deps }
}

fn find_tool(env: &str, candidates: &[PathBuf]) -> PathBuf {
    if let Some(p) = std::env::var_os(env) {
        return PathBuf::from(p);
    }
    candidates
        .iter()
        .find(|p| p.exists())
        .cloned()
        .unwrap_or_else(|| die(&format!("none of {candidates:?} exists; set {env}")))
}

/// `--lean-link` / `--lean-ld`: the first missing tool of the Lean link, as an error message. A
/// missing tool is an error, like the three `repo_root` checks, never a fallback (#1004: without
/// lean-ld every link went to rust-lld, without link-check every executable was "not checked",
/// and both runs ended with status 0).
fn missing_link_tool(root: &Path, lean_link: bool, lean_ld: bool, bin_check: bool) -> Option<String> {
    [
        (lean_link, "lean-link", ""),
        (lean_ld, "lean-ld", ", or link with rust-lld (--lean-link --rust-lld)"),
        ((lean_link || lean_ld) && bin_check, "link-check", ", or pass --no-binary-check"),
    ]
    .into_iter()
    .find_map(|(needed, tool, opt_out)| {
        let p = root.join(".lake/build/bin").join(tool);
        (needed && !p.exists())
            .then(|| format!("{} missing (FV_ROOT={}); build it: lake build {tool}{opt_out}", p.display(), root.display()))
    })
}

fn repo_root() -> PathBuf {
    let r = std::env::var_os("FV_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.."));
    let r = r.canonicalize().unwrap_or(r);
    for (p, how) in [
        (".lake/build/bin/lean-backend", "lake build lean-backend"),
        ("rust/target/release/clif-data-export", "cargo build --release -p clif-data-export (in rust/)"),
        (".lake/build/bin/clif-decode", "lake build clif-decode"),
    ] {
        if !r.join(p).exists() {
            die(&format!("{} missing (FV_ROOT={}); build it: {how}", r.join(p).display(), r.display()));
        }
    }
    r
}

fn value_of(args: &[String], opt: &str) -> Option<String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == opt {
            return it.next().cloned();
        }
        if let Some(v) = a.strip_prefix(&format!("{opt}=")) {
            return Some(v.to_string());
        }
    }
    None
}

/// Everything that changes the Lean side of a build but not cargo's fingerprints.
fn stamp_of(cfg: &Config, wrapper: &Path, backend: &str) -> String {
    let mut s = String::new();
    for p in [cfg.lean_backend(), cfg.data_export(), cfg.decode(), wrapper.to_path_buf()] {
        let m = std::fs::metadata(&p).ok();
        s.push_str(&format!(
            "{} {} {:?}\n",
            p.display(),
            m.as_ref().map(|m| m.len()).unwrap_or(0),
            m.and_then(|m| m.modified().ok())
        ));
    }
    // the codegen backend (a rebuilt unwinding cg_clif at the same path must rebuild everything)
    let m = std::fs::metadata(backend).ok();
    s.push_str(&format!("backend {backend} {} {:?}\n", m.as_ref().map(|m| m.len()).unwrap_or(0), m.and_then(|m| m.modified().ok())));
    s.push_str(&format!("midval={}\n", cfg.midval));
    for k in ["FV_SKIP", "FV_ONLY"] {
        s.push_str(&format!("{k}={}\n", std::env::var(k).unwrap_or_default()));
    }
    // `--exe-kind`: an executable deferred in one build is fresh to cargo in the next
    s.push_str(&format!("exe-kind={}\n", cfg.exe_kind.as_deref().unwrap_or_default()));
    for (d, p) in &cfg.pkg_skip {
        s.push_str(&format!("skip {} {p}\n", d.display()));
    }
    for p in &cfg.skip_deps {
        s.push_str(&format!("skip-dep {p}\n"));
    }
    s
}

fn report_path(target: &Path) -> PathBuf {
    target.join("fv-report.json")
}

fn cmd_report(args: &[String]) -> i32 {
    let toolchain = std::env::var("FV_TOOLCHAIN").unwrap_or(TOOLCHAIN.into());
    let cargo = which_tool(&toolchain, "cargo");
    let target = metadata(&cargo, &toolchain, value_of(args, "--manifest-path").as_deref()).target;
    let p = report_path(&target);
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| die(&format!("{}: {e} (run `cargo fv build` first)", p.display())));
    if args.iter().any(|a| a == "--json") {
        println!("{text}");
        return 0;
    }
    let r: Report = serde_json::from_str(&text).unwrap_or_else(|e| die(&format!("{}: {e}", p.display())));
    print!("{}", r.summary(args.iter().any(|a| a == "--functions")));
    0
}

fn cmd_link_proof(args: &[String]) -> i32 {
    let toolchain = std::env::var("FV_TOOLCHAIN").unwrap_or(TOOLCHAIN.into());
    let cargo = which_tool(&toolchain, "cargo");
    let target = metadata(&cargo, &toolchain, value_of(args, "--manifest-path").as_deref()).target;
    match cargo_fv::linkproof::run(&target, &repo_root(), args) {
        Ok(c) => c,
        Err(e) => die(&e),
    }
}

fn main() {
    let mut argv: Vec<String> = std::env::args().skip(1).collect();
    if argv.first().map(String::as_str) == Some("fv") {
        argv.remove(0);
    }
    let Some(sub) = argv.first().cloned() else { die(USAGE) };
    let rest = argv[1..].to_vec();
    let code = match sub.as_str() {
        "build" | "run" | "test" => cmd_cargo(&sub, rest),
        "report" => cmd_report(&rest),
        "link-proof" => cmd_link_proof(&rest),
        "help" | "--help" | "-h" => {
            println!("{USAGE}");
            0
        }
        _ => die(&format!("unknown command `{sub}`\n{USAGE}")),
    };
    std::process::exit(code);
}

fn cmd_cargo(sub: &str, rest: Vec<String>) -> i32 {
    let (before, after): (Vec<String>, Vec<String>) = match rest.iter().position(|a| a == "--") {
        Some(i) => (rest[..i].to_vec(), rest[i + 1..].to_vec()),
        None => (rest, vec![]),
    };
    let mut mode = Mode::Plain;
    let mut no_fallback = false;
    let mut keep_temps = false;
    let mut trap_replaced = false;
    let mut panic_abort = false;
    let mut members_only = false;
    let mut bin_check = true;
    let mut lean_link = false;
    let mut lean_ld = false;
    let mut rust_lld = false;
    let mut verified = false;
    let mut build_std = false;
    let mut midval: Option<bool> = None;
    let mut exe_kind: Option<String> = None;
    let mut cargo_args = Vec::new();
    let mut it = before.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--opt" => mode = Mode::Opt,
            "--opt-proven-only" => mode = Mode::OptProven,
            "--no-fallback" => no_fallback = true,
            "--keep-temps" => keep_temps = true,
            "--trap-replaced" => trap_replaced = true,
            "--panic-abort" => panic_abort = true,
            "--members-only" => members_only = true,
            "--no-binary-check" => bin_check = false,
            "--lean-link" => {
                lean_link = true;
                keep_temps = true;
            }
            "--verified" => verified = true,
            "--lean-ld" => lean_ld = true,
            "--rust-lld" => rust_lld = true,
            "--build-std" => build_std = true,
            "--midval" => midval = Some(true),
            "--no-midval" => midval = Some(false),
            "--exe-kind" => exe_kind = Some(it.next().unwrap_or_else(|| die("--exe-kind needs a value: bin or test"))),
            _ if a.starts_with("--exe-kind=") => exe_kind = Some(a["--exe-kind=".len()..].to_string()),
            _ => cargo_args.push(a),
        }
    }
    if lean_ld && rust_lld {
        die("--lean-ld and --rust-lld exclude each other");
    }
    // `--lean-link` links with the Lean static linker `lean-ld` unless `--rust-lld` is given
    let lean_ld = lean_ld || (lean_link && !rust_lld);
    if verified && !lean_link {
        die("--verified needs --lean-link (it makes the Lean linker fail closed)");
    }
    if lean_link && mode == Mode::Opt {
        die("--lean-link compiles with the proven mid-end rules only (lean-link --opt); use --opt-proven-only");
    }
    if let Some(k) = exe_kind.as_deref().filter(|k| !matches!(*k, "bin" | "test")) {
        die(&format!("--exe-kind {k}: bin (binaries) or test (test harnesses)"));
    }
    // a deferred executable has no region and no binary check: its outcomes must never count
    if let Some(k) = exe_kind.as_deref() {
        let no_run = cargo_args.iter().any(|a| a == "--no-run");
        if (sub == "run" && k == "test") || (sub == "test" && k == "bin" && !no_run) {
            die(&format!(
                "--exe-kind {k} defers the executables `cargo {sub}` would run; add --no-run or use the other kind"
            ));
        }
    }
    // #1119: the mid-end validator, on by default wherever the executable theorems cover it
    // (plain mode; with `--lean-link` only `--verified`, whose lean-link re-decides the pairs)
    let midval_applies = mode == Mode::Plain && (!lean_link || verified);
    if midval == Some(true) && !midval_applies {
        die("--midval is for plain mode, with --lean-link only with --verified (#1119: lean-link names the theorems through the mid-end validator on the source domain --verified decides)");
    }
    let no_midval = midval == Some(false) && midval_applies;
    let midval = midval.unwrap_or(true) && midval_applies;
    if value_of(&cargo_args, "--target").is_some() {
        die(&format!("cargo fv always builds for {TARGET}; drop --target"));
    }
    let profile = match value_of(&cargo_args, "--profile") {
        Some(p) if p == "dev" || p == "test" => "debug".to_string(),
        Some(p) if p == "bench" => "release".to_string(),
        Some(p) => p,
        None if cargo_args.iter().any(|a| a == "--release" || a == "-r") => "release".into(),
        None => "debug".into(),
    };

    let toolchain = std::env::var("FV_TOOLCHAIN").unwrap_or(TOOLCHAIN.into());
    let cargo = which_tool(&toolchain, "cargo");
    let rustc = which_tool(&toolchain, "rustc");
    let rustdoc = which_tool(&toolchain, "rustdoc");
    let root = repo_root();
    if let Some(msg) = missing_link_tool(&root, lean_link, lean_ld, bin_check) {
        die(&msg);
    }
    let Meta { members, target, skip: pkg_skip, mut skip_deps } =
        metadata(&cargo, &toolchain, value_of(&cargo_args, "--manifest-path").as_deref());
    let sysroot = PathBuf::from(capture(Command::new(&rustc).arg("--print").arg("sysroot")).trim());
    let host = capture(Command::new(&rustc).arg("-vV"))
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(String::from))
        .unwrap_or_else(|| die("rustc -vV: no host"));
    let bin = sysroot.join("lib/rustlib").join(&host).join("bin");
    // Codegen backend: cg_clif with this repository's patch (scripts/build-cg-clif.sh), which
    // writes each function's external-name table and the module's declarations into its dump
    // (the identities `clif-decode` reads; docs/contracts/frontend.md). With panic=unwind the
    // build with cg_clif's `unwinding` feature (landing pads: Drop during unwinding,
    // catch_unwind); with panic=abort the one without: the unwinding one would turn every call
    // that may unwind into a `try_call` with a terminate edge (rustc's abort_unwinding_calls),
    // and those functions would fall back. The shipped cg_clif writes no tables.
    let variant = if panic_abort { "abort" } else { "unwind" };
    let patched = root.join(format!("target/cg_clif/{variant}/librustc_codegen_cranelift.so"));
    let backend: String = match std::env::var("FV_CG_CLIF") {
        Ok(v) if v == "cranelift" => die("FV_CG_CLIF=cranelift: the shipped cg_clif writes no external-name tables; build the patched one with scripts/build-cg-clif.sh (docs/USAGE.md)"),
        Ok(v) if Path::new(&v).exists() => v,
        Ok(v) => die(&format!("FV_CG_CLIF={v}: no such file (a cg_clif .so built by scripts/build-cg-clif.sh)")),
        Err(_) if patched.exists() => patched.display().to_string(),
        Err(_) => die(&format!("{} missing: build the patched cg_clif with scripts/build-cg-clif.sh (docs/USAGE.md)", patched.display())),
    };
    let panic_desc = if panic_abort {
        format!("abort (cg_clif: {backend})")
    } else {
        format!("unwind (cg_clif with unwinding: {backend})")
    };
    // `FV_SKIP_DEPS=a,b`: more dependency packages that keep plain cg_clif
    skip_deps.extend(
        std::env::var("FV_SKIP_DEPS").unwrap_or_default().split([',', ' ']).filter(|s| !s.is_empty()).map(String::from),
    );
    skip_deps.sort();
    skip_deps.dedup();
    // one target dir per configuration that changes the objects (cargo does not see FV_*)
    let fv_dir = target.join("fv").join(format!(
        "{}{}{}{}{}{}{}{}{}",
        mode.name(),
        if members_only { "-members" } else { "" },
        if trap_replaced { "-trap" } else { "" },
        if panic_abort { "-abort" } else { "" },
        if lean_link { "-leanlink" } else { "" },
        if verified { "-verified" } else { "" },
        if lean_ld { "-leanld" } else { "" },
        if build_std { "-std" } else { "" },
        if no_midval { "-nomidval" } else { "" }
    ));
    let cfg = Config {
        root,
        mode,
        members,
        members_only,
        skip_deps,
        report_dir: fv_dir.join("units"),
        tmp_dir: fv_dir.join("tmp"),
        rust_lld: find_tool("FV_RUST_LLD", &[bin.join("rust-lld")]),
        objcopy: find_tool("FV_OBJCOPY", &["/usr/lib/llvm-18/bin/llvm-objcopy".into(), bin.join("rust-objcopy")]),
        ar: find_tool("FV_AR", &["/usr/lib/llvm-18/bin/llvm-ar".into()]),
        jobs: std::env::var("FV_JOBS")
            .ok()
            .and_then(|j| j.parse().ok())
            .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4)),
        keep_temps,
        bin_check,
        trap_replaced,
        lean_link,
        lean_link_verified: verified,
        lean_ld,
        pkg_skip,
        fn_time_limit: cargo_fv::config::parse_fn_time_limit(std::env::var("FV_FN_TIME_LIMIT").ok().as_deref())
            .unwrap_or_else(|e| die(&e)),
        midval,
        backend_serve: std::env::var("FV_BACKEND_SERVE").map_or(true, |v| v.trim() != "0"),
        serve_retire_mb: cargo_fv::config::parse_serve_retire_mb(std::env::var("FV_SERVE_RETIRE_MB").ok().as_deref())
            .unwrap_or_else(|e| die(&e)),
        exe_kind,
    };
    let wrapper = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|d| d.join("fv-rustc")))
        .filter(|p| p.exists())
        .unwrap_or_else(|| die("fv-rustc not found next to cargo-fv (build both: cargo build --release -p cargo-fv)"));

    // RUSTFLAGS for target crates (build scripts and proc macros are host crates: untouched)
    let mut flags: Vec<String> = match std::env::var("CARGO_ENCODED_RUSTFLAGS") {
        Ok(f) if !f.is_empty() => f.split('\x1f').map(String::from).collect(),
        _ => std::env::var("RUSTFLAGS").unwrap_or_default().split_whitespace().map(String::from).collect(),
    };
    flags.push(format!("-Zcodegen-backend={backend}"));
    let mut docflags: Vec<String> = std::env::var("RUSTDOCFLAGS").unwrap_or_default().split_whitespace().map(String::from).collect();
    if panic_abort {
        flags.extend(["-Cpanic=abort", "-Zpanic-abort-tests"].map(String::from));
        docflags.extend(["-Cpanic=abort", "-Zpanic-abort-tests"].map(String::from));
    }
    // `--build-std`: the standard library is compiled like a dependency (`-Zbuild-std`), from the
    // library sources scripts/build-cg-clif.sh prepares: the toolchain's `rust-src` with
    // cg_clif's own patch removing the 128-bit atomic types (cg_clif cannot compile 128-bit
    // atomics; it uses the same patch for its sysroot)
    let std_src = build_std.then(|| {
        let p = std::env::var_os("FV_STD_SRC")
            .map(PathBuf::from)
            .unwrap_or_else(|| cfg.root.join("target/cg_clif/std-src/library"));
        if !p.join("std/Cargo.toml").exists() {
            die(&format!("--build-std: {} is not a library source tree; prepare it with scripts/build-cg-clif.sh (docs/USAGE.md)", p.display()));
        }
        p
    });
    if build_std {
        cargo_args.push(format!("-Zbuild-std=std,{}", if panic_abort { "panic_abort" } else { "panic_unwind" }));
    }
    let runner_var = "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUNNER";
    // The pinned toolchain's lib dir first: `cargo fv` itself may run under another toolchain's
    // rustup proxy (e.g. a rust-toolchain.toml above the crate), which put that toolchain's lib
    // dir in LD_LIBRARY_PATH; cargo adds the sysroot's rustlib/<host>/lib (holding a
    // librustc_driver when rustc-dev is installed) for build scripts, and a build script that
    // runs `$RUSTC` (libc, serde, …) then needs this toolchain's libLLVM.
    let ld_path = {
        let mut p = vec![sysroot.join("lib")];
        p.extend(std::env::var_os("LD_LIBRARY_PATH").map(|v| std::env::split_paths(&v).collect::<Vec<_>>()).unwrap_or_default());
        std::env::join_paths(p).unwrap_or_else(|e| die(&format!("LD_LIBRARY_PATH: {e}")))
    };
    let setup = |c: &mut Command| {
        c.env("LD_LIBRARY_PATH", &ld_path);
        c.env("RUSTUP_TOOLCHAIN", &toolchain)
            .env("RUSTC", &rustc)
            .env("RUSTDOC", &rustdoc)
            .env("RUSTC_WRAPPER", &wrapper)
            .env("CARGO_TARGET_DIR", &fv_dir)
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER", &cfg.rust_lld)
            .env("CARGO_ENCODED_RUSTFLAGS", flags.join("\x1f"))
            .env_remove("RUSTFLAGS")
            .env("RUSTDOCFLAGS", docflags.join(" "))
            .envs(cfg.to_env());
        if let Some(p) = &std_src {
            // cargo's `-Zbuild-std` source root
            c.env("__CARGO_TESTS_ONLY_SRC_ROOT", p);
        }
        if std::env::var_os(runner_var).is_none() {
            c.env(runner_var, "qemu-aarch64-static");
        }
    };

    // cargo does not see the Lean tools or the FV settings: when they change, every unit we
    // compile (members and dependencies) is stale, so the profile's target-side output is
    // removed as a whole (host build scripts and proc macros live elsewhere and stay)
    let stamp_path = fv_dir.join(format!("fv-stamp.{profile}"));
    let stamp = stamp_of(&cfg, &wrapper, &backend);
    if std::fs::read_to_string(&stamp_path).ok().as_deref() != Some(stamp.as_str()) {
        let out = fv_dir.join(TARGET).join(&profile);
        if out.exists() {
            eprintln!("cargo fv: the Lean tools or the FV settings changed: rebuilding every target crate ({})", out.display());
            for d in [&out, &cfg.report_dir] {
                if let Err(e) = std::fs::remove_dir_all(d) {
                    if d.exists() {
                        die(&format!("{}: {e}", d.display()));
                    }
                }
            }
        }
        let _ = std::fs::create_dir_all(&fv_dir);
        let _ = std::fs::write(&stamp_path, &stamp);
    }

    // phase 1: build (artifact list from cargo's JSON messages); its wall time on a `timing:` line
    let build_start = Instant::now();
    let build_sub = if sub == "test" { "test" } else { "build" };
    let mut b = Command::new(&cargo);
    b.arg(build_sub);
    let no_run = cargo_args.iter().any(|a| a == "--no-run");
    if sub == "test" && !no_run {
        b.arg("--no-run");
    }
    b.args(&cargo_args).args(["--target", TARGET, "--message-format=json-render-diagnostics"]);
    setup(&mut b);
    b.stdout(Stdio::piped()).stderr(Stdio::inherit());
    let out = b.output().unwrap_or_else(|e| die(&format!("{}: {e}", cargo.display())));
    eprintln!(
        "cargo fv: timing: build {} s (cargo {build_sub}: rustc with cg_clif, lean-backend per function, the links)",
        build_start.elapsed().as_secs()
    );
    // every target unit cargo reported (members and dependencies, fresh or rebuilt)
    let mut artifacts: HashSet<(u64, u64)> = HashSet::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        if v["reason"] != "compiler-artifact" {
            continue;
        }
        let mut paths: Vec<&str> = v["filenames"].as_array().into_iter().flatten().filter_map(|f| f.as_str()).collect();
        paths.extend(v["executable"].as_str());
        for p in paths {
            if let Ok(m) = std::fs::metadata(p) {
                artifacts.insert((m.dev(), m.ino()));
            }
        }
    }
    let mut units: Vec<UnitReport> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(&cfg.report_dir) {
        for e in rd.flatten() {
            let Ok(text) = std::fs::read_to_string(e.path()) else { continue };
            let Ok(u) = serde_json::from_str::<UnitReport>(&text) else { continue };
            if std::fs::metadata(&u.artifact).is_ok_and(|m| artifacts.contains(&(m.dev(), m.ino()))) {
                units.push(u);
            }
        }
    }
    // members first, then dependencies, then the standard library
    units.sort_by(|a, b| {
        (a.dep, a.std, &a.package, &a.crate_name, &a.kind, &a.src, &a.unit)
            .cmp(&(b.dep, b.std, &b.package, &b.crate_name, &b.kind, &b.src, &b.unit))
    });
    let mut report = Report::new(&profile, mode.name(), &panic_desc, units);
    let rp = report_path(&target);
    let _ = std::fs::write(&rp, serde_json::to_string_pretty(&report).expect("report serialises"));
    if !out.status.success() {
        return out.status.code().unwrap_or(1);
    }
    eprint!("{}", report.summary(false));
    let exes: Vec<usize> = report.units.iter().filter_map(|u| u.unit.binary.as_ref()).map(|b| b.lean_functions_linked).collect();
    let (m, d, st) = (&report.members, &report.deps, &report.std);
    let std_part =
        if build_std { format!(", std {} of {} ({} verified)", st.verified + st.unverified, st.functions, st.verified) } else { String::new() };
    eprintln!(
        "cargo fv: {} of {} functions compiled by the Lean backend ({} verified): your crate(s) {} of {} ({} verified), dependencies {} of {} ({} verified){std_part}; report: {}",
        report.totals.verified + report.totals.unverified,
        report.totals.functions,
        report.totals.verified,
        m.verified + m.unverified,
        m.functions,
        m.verified,
        d.verified + d.unverified,
        d.functions,
        d.verified,
        rp.display()
    );
    // #1096: what "verified" means per function: the theorem lean-backend named for it, every
    // checkable premise of which it decided; the normal-returns-only ones separately
    if !report.totals.by_theorem.is_empty() {
        let per: Vec<String> = report.totals.by_theorem.iter().map(|(t, n)| format!("{n} {t}")).collect();
        eprintln!("cargo fv: verified functions by theorem: {}", per.join("; "));
    }
    // #1119: keyed on the dumps' header (`opt_level`), not on `--release`, so a profile raising
    // `opt-level` (memchr's and base64's `[profile.test]`, crypto-bigint's `[profile.dev]`) counts
    if let Some(note) = report.unopt_input_note() {
        eprintln!("cargo fv: {note}");
    }
    if !exes.is_empty() {
        eprintln!(
            "cargo fv: checked {} linked executable(s): {} function symbols in total resolve to Lean-compiled code (\"Lean in exe\", members and dependencies)",
            exes.len(),
            exes.iter().sum::<usize>()
        );
    }
    for b in report.units.iter().filter_map(|u| u.unit.binary.as_ref()) {
        if let Some(c) = &b.lean_link {
            eprintln!("cargo fv: lean-link {}: covered by {c}", b.path);
        }
    }
    // `--exe-kind`: the executables of the other kind, linked without the executable-level work;
    // a gate that runs the builds of both kinds requires each of them checked in another build
    // (scripts/gate-line-check.py --merge)
    for p in report.units.iter().filter_map(|u| u.unit.deferred.as_ref()) {
        eprintln!(
            "cargo fv: executable {p}: deferred (--exe-kind {}): no region and no binary check in this build",
            cfg.exe_kind.as_deref().unwrap_or_default()
        );
    }
    // #1048: the verified functions `lean-link --verified` leaves out of an executable's region
    // (a per-function input condition fails): cg_clif's code is linked for them there, so the
    // binary check does not cover them. "Verified" above is per function; this says how many of
    // them are left out (the executables' exclusion lists, which the links ran without) and how
    // many functions the regions hold (#1096 row B6: lean-link's own count per executable, not
    // inferred as "verified minus left out", which counted a function the link dropped or no
    // executable links as inside).
    let linked: Vec<&BinaryCheck> =
        report.units.iter().filter_map(|u| u.unit.binary.as_ref()).filter(|b| b.lean_link.is_some()).collect();
    if !linked.is_empty() {
        let mut left: HashSet<String> = HashSet::new();
        for c in linked.iter().filter_map(|b| b.lean_link.as_ref()) {
            if let Some(text) = left_out_file(c).and_then(|p| std::fs::read_to_string(p).ok()) {
                left.extend(text.lines().filter(|l| !l.is_empty()).map(|l| unmangled(l).to_string()));
            }
        }
        let out = report
            .units
            .iter()
            .flat_map(|u| u.unit.functions.iter())
            .filter(|f| matches!(f.status, Status::Verified) && left.contains(unmangled(&f.symbol)))
            .count();
        let counted: Vec<usize> = linked.iter().filter_map(|b| b.lean_link_region).collect();
        eprintln!(
            "cargo fv: --lean-link: the regions lean-link wrote hold {} function(s) (lean-link's count, summed over {} of the {} linked executable(s); a function in several executables counts in each); {} of the {} verified functions are left out of a region with cg_clif's code linked (lean-link --verified: a per-function input condition fails)",
            counted.iter().sum::<usize>(),
            counted.len(),
            linked.len(),
            out,
            report.totals.verified
        );
    }
    if bin_check {
        // the binary-level theorem's checks, per linked executable with Lean-compiled code; an
        // executable counts as verified only when the theorem's instance covers every
        // Lean-compiled function in it (#1130): lean-link's region count with --lean-link, else
        // the markers resolved in the executable. `FV_LINK_CHECK_JOBS` checks at a time, their
        // lines in the executables' order
        let manifest = value_of(&cargo_args, "--manifest-path");
        let jobs = std::env::var("FV_LINK_CHECK_JOBS")
            .ok()
            .and_then(|j| j.parse().ok())
            .unwrap_or(cargo_fv::bincheck::LINK_CHECK_JOBS);
        let mut targets: Vec<&mut BinaryCheck> = report
            .units
            .iter_mut()
            .filter_map(|u| u.unit.binary.as_mut())
            .filter(|b| b.note.is_none() && b.lean_functions_linked > 0)
            .collect();
        let todo: Vec<(&str, usize, &'static str)> = targets
            .iter()
            .map(|b| match b.lean_link_region {
                Some(n) => (b.path.as_str(), n, "lean-link's region count"),
                None => (b.path.as_str(), b.lean_functions_linked, "the Lean markers resolved in the executable"),
            })
            .collect();
        let mut verdicts = Vec::with_capacity(todo.len());
        let checks_start = Instant::now();
        cargo_fv::bincheck::map_ordered(
            &todo,
            jobs,
            |&(path, functions, from)| {
                let t = Instant::now();
                let v = cargo_fv::bincheck::cover(cargo_fv::bincheck::check(&fv_dir, path, manifest.as_deref()), functions, from);
                (v, t.elapsed().as_secs())
            },
            |k, (v, secs)| {
                eprintln!("cargo fv: binary {}: {}", todo[k].0, v.summary);
                eprintln!("cargo fv: timing: binary check {} s: {}", secs, todo[k].0);
                verdicts.push((todo[k].1, todo[k].2, v));
            },
        );
        if !todo.is_empty() {
            eprintln!("cargo fv: timing: binary checks {} s ({jobs} at a time)", checks_start.elapsed().as_secs());
        }
        let (mut checked, mut verified, mut fns, mut covered) = (0, 0, 0, 0);
        for (b, (functions, from, v)) in targets.iter_mut().zip(verdicts) {
            checked += 1;
            verified += usize::from(v.verified);
            fns += functions;
            covered += v.checked.unwrap_or(0).min(functions);
            b.bin_check = Some(BinCheckVerdict {
                functions,
                functions_from: from.into(),
                checked: v.checked,
                verified: v.verified,
                summary: v.summary,
            });
        }
        if checked > 0 {
            eprintln!(
                "cargo fv: binary check: {verified} of {checked} executable(s) verified (docs/contracts/e2e.md, \"Binary level (M9)\"); the theorems link-check names cover {covered} of their {fns} Lean-compiled function(s) (per executable: lean-link's region count with --lean-link, else its resolved Lean markers; a function in several executables counts in each)"
            );
            let _ = std::fs::write(&rp, serde_json::to_string_pretty(&report).expect("report serialises"));
        }
    }
    let mism = report.binary_mismatches();
    if !mism.is_empty() {
        for m in &mism {
            eprintln!("cargo fv: binary check failed: {m}");
        }
        return 1;
    }
    if no_fallback {
        // the members: dependencies keep the fallbacks the Lean backend cannot cover (floats,
        // SIMD, …); `cargo fv report` lists them with reasons
        let fb: Vec<_> = report.fallbacks().into_iter().filter(|(u, _)| !u.dep).collect();
        if !fb.is_empty() {
            eprintln!("cargo fv: --no-fallback: {} functions of the workspace members keep cg_clif's code:", fb.len());
            for (u, f) in fb.iter().take(30) {
                eprintln!("  {} ({}): {} — {}", u.crate_name, u.kind, f.instance, f.reason.as_deref().unwrap_or("?"));
            }
            return 1;
        }
        if !report.units.iter().any(|u| !u.unit.dep) {
            eprintln!("cargo fv: --no-fallback: no workspace member was compiled");
            return 1;
        }
    }
    if sub == "build" || no_run {
        return 0;
    }

    // phase 2: run (everything is fresh now)
    let mut r = Command::new(&cargo);
    r.arg(sub).args(&cargo_args).args(["--target", TARGET]);
    if !after.is_empty() {
        r.arg("--").args(&after);
    }
    setup(&mut r);
    match r.status() {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => die(&format!("{}: {e}", cargo.display())),
    }
}

/// The file of the functions `lean-link --verified` left out of an executable's region, from its
/// coverage text (`…; N function(s) outside the input conditions keep cg_clif's code (FILE)`).
fn left_out_file(coverage: &str) -> Option<&str> {
    const KEY: &str = "outside the input conditions keep cg_clif's code (";
    let i = coverage.find(KEY)? + KEY.len();
    coverage[i..].strip_suffix(')')
}

/// A symbol without the `__fv_<hash>_` prefix the region gives internal symbols.
fn unmangled(s: &str) -> &str {
    match s.strip_prefix("__fv_").and_then(|r| r.split_once('_')) {
        Some((h, rest)) if !h.is_empty() && h.bytes().all(|b| b.is_ascii_hexdigit()) => rest,
        _ => s,
    }
}

#[cfg(test)]
mod tests {
    use super::missing_link_tool;

    /// #1004: with `--lean-link` / `--lean-ld` a missing tool is an error unless its opt-out is given.
    #[test]
    fn missing_link_tools_are_errors() {
        let root = std::env::temp_dir().join(format!("cargo-fv-test-{}", std::process::id()));
        let bin = root.join(".lake/build/bin");
        std::fs::create_dir_all(&bin).unwrap();
        let missing = |link, ld, check| missing_link_tool(&root, link, ld, check);
        // plain `cargo fv`: none of the three is required
        assert_eq!(missing(false, false, true), None);
        // `--lean-link` (lean-ld by default): lean-link, then lean-ld, then link-check
        assert!(missing(true, true, true).unwrap().contains("lean-link missing"));
        std::fs::write(bin.join("lean-link"), "").unwrap();
        assert!(missing(true, true, true).unwrap().contains("lean-ld missing"));
        // `--rust-lld` opts out of lean-ld, not of link-check
        assert!(missing(true, false, true).unwrap().contains("link-check missing"));
        std::fs::write(bin.join("lean-ld"), "").unwrap();
        assert!(missing(true, true, true).unwrap().contains("link-check missing"));
        // an explicit `--lean-ld` without `--lean-link` needs the checker too
        assert!(missing(false, true, true).unwrap().contains("link-check missing"));
        // `--no-binary-check` opts out of link-check
        assert_eq!(missing(true, true, false), None);
        assert_eq!(missing(false, true, false), None);
        std::fs::write(bin.join("link-check"), "").unwrap();
        assert_eq!(missing(true, true, true), None);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
