//! Configuration shared by `cargo-fv` and `fv-rustc`, passed through `FV_*` environment
//! variables (cargo runs the wrapper; nothing else connects the two).
use std::path::{Path, PathBuf};

/// Which Lean pipeline compiles the functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Backend only. A compiled function is verified when lean-backend names its per-function
    /// theorem (`FVTest/Backend/FnVerdict.lean`: the Stock routes'
    /// `E2E.backend_correct_world_niX_semantic_return_pins`, the legacy route's
    /// `E2E.backend_correct_final_cleanup` family, the typed scope's theorems).
    Plain,
    /// `--opt-proven-only`: the Lean mid-end (`Opt.optimizeExe`) with the proven rule set; the
    /// per-function theorem is `E2E.backend_correct_opt_exe_cleanup` (`i128`-legalised functions:
    /// `E2E.backend_correct_legal_opt_wide_cleanup`), as lean-backend names it.
    OptProven,
    /// `--opt`: the Lean mid-end with every simplify rule, most of them unproven, so no
    /// function is reported verified.
    Opt,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Mode::Plain => "plain",
            Mode::OptProven => "opt-proven-only",
            Mode::Opt => "opt",
        }
    }
    pub fn parse(s: &str) -> Option<Mode> {
        match s {
            "plain" => Some(Mode::Plain),
            "opt-proven-only" => Some(Mode::OptProven),
            "opt" => Some(Mode::Opt),
            _ => None,
        }
    }
    /// Extra `lean-backend` arguments.
    pub fn backend_args(self) -> &'static [&'static str] {
        match self {
            Mode::Plain => &["--dead-cleanup"],
            Mode::OptProven => &["--opt-proven-only", "--dead-cleanup"],
            Mode::Opt => &["--opt", "--dead-cleanup"],
        }
    }
}

/// Everything the wrapper needs; `cargo-fv` fills it in, `fv-rustc` reads it back.
#[derive(Clone, Debug)]
pub struct Config {
    /// The repository root (lean-backend, clif-decode, clif-data-export).
    pub root: PathBuf,
    pub mode: Mode,
    /// `CARGO_MANIFEST_DIR`s of the workspace members.
    pub members: Vec<PathBuf>,
    /// `--members-only`: only the members are compiled by us (dependencies: plain cg_clif).
    /// Otherwise every crate compiled for the target is, except the packages in `skip_deps`.
    pub members_only: bool,
    /// Dependency packages that keep plain cg_clif (`package.metadata.fv.skip-deps`,
    /// `workspace.metadata.fv.skip-deps`, `FV_SKIP_DEPS`).
    pub skip_deps: Vec<String>,
    /// Per-unit reports (`<unit>.json`).
    pub report_dir: PathBuf,
    /// Scratch space (one directory per codegen unit, removed unless `keep_temps`).
    pub tmp_dir: PathBuf,
    pub rust_lld: PathBuf,
    pub objcopy: PathBuf,
    pub ar: PathBuf,
    /// `lean-backend` processes at a time, across all fv-rustc processes of the build.
    pub jobs: usize,
    pub keep_temps: bool,
    /// Keep what the per-executable binary check needs (`cargo fv link-proof`'s inputs: the
    /// compiled CLIF, the regalloc outputs, the link maps), without the objects; off with
    /// `--no-binary-check`.
    pub bin_check: bool,
    /// Overwrite cg_clif's replaced function bodies with traps (`--trap-replaced`).
    pub trap_replaced: bool,
    /// `--lean-link`: the Lean linker (`lake exe lean-link`, `Link.leanLink`) writes the
    /// program part of every executable: the Lean-compiled code is not merged into the codegen
    /// units but linked as one region (`.text.fvlean`), whose bytes the Lean linker computes.
    pub lean_link: bool,
    /// `--lean-link --verified`: the Lean linker fails closed (`lake exe lean-link --verified`):
    /// an executable whose program part is outside the compiler's source domain (`SrcScopeB`)
    /// or input conditions (`InScopeP`) is an error instead of a bare-linker fallback.
    pub lean_link_verified: bool,
    /// `--lean-ld`: the executable is linked by the Lean static linker (`lake exe lean-ld`,
    /// `Link.Ld.link`, docs/research/lean-linker.md §6) instead of rust-lld; rust-lld stays for
    /// relocatable links (`ld -r`), and links the executable when `lean-ld` rejects an input.
    pub lean_ld: bool,
    /// `[package.metadata.fv] skip = [...]` of the members: (manifest dir, pattern); matching
    /// functions keep cg_clif's code.
    pub pkg_skip: Vec<(PathBuf, String)>,
    /// Wall-time watchdog of one `lean-backend` run, in seconds (`FV_FN_TIME_LIMIT`; 0: none).
    /// On expiry the run is killed and the build FAILS, naming the function (#1074: a function
    /// must not block a build forever). Never a fallback: a verdict that depended on the
    /// machine's load would make the verified counts flap.
    pub fn_time_limit: u64,
    /// The mid-end validator (#1119; on unless `--no-midval`, in plain mode and with `--lean-link
    /// --verified`): a function whose dump header says
    /// cg_clif optimised it (`opt_level` not `none`) is compiled with `lean-backend --midval-opt
    /// <stem>.opt.clif`: Cranelift's optimised function when lean-backend decides the mid-end
    /// validator's re-check (`Opt.MidVal.checkCertC`) and its theorem composes with the validator
    /// (a theorem about the `.unopt.clif`), else the `.unopt.clif` exactly as without it.
    pub midval: bool,
    /// `lean-backend --serve` workers (`FV_BACKEND_SERVE`, on unless `0`): each function's run
    /// goes to a long-lived worker of this process instead of a process of its own (the same
    /// run without the process start; [`crate::serve`]).
    pub backend_serve: bool,
    /// `FV_SERVE_RETIRE_MB` (default [`DEFAULT_SERVE_RETIRE_MB`]): the peak RSS the idle
    /// workers of one `fv-rustc` process may hold together (the oldest are stopped beyond it).
    pub serve_retire_mb: u64,
    /// `--exe-kind KIND`: only the executables of this kind (`bin`: binaries; `test`: test
    /// harnesses) get the executable-level work, the region with `--lean-link` and the binary
    /// check; the build's other executables are linked from their objects alone (cg_clif's code
    /// with `--lean-link`) and reported as deferred. `None`: every executable.
    pub exe_kind: Option<String>,
}

fn var(k: &str) -> Result<String, String> {
    std::env::var(k).map_err(|_| format!("{k} is not set (fv-rustc runs under `cargo fv`)"))
}

/// `FV_FN_TIME_LIMIT`'s default, in seconds: 2 h, far above the slowest function known to
/// finish (#1074).
pub const DEFAULT_FN_TIME_LIMIT: u64 = 7200;

/// `FV_FN_TIME_LIMIT`: seconds (`0` or `off`: no limit); unset: [`DEFAULT_FN_TIME_LIMIT`].
pub fn parse_fn_time_limit(v: Option<&str>) -> Result<u64, String> {
    match v.map(str::trim) {
        None | Some("") => Ok(DEFAULT_FN_TIME_LIMIT),
        Some("off") => Ok(0),
        Some(s) => s.parse().map_err(|_| format!("FV_FN_TIME_LIMIT={s}: not a number of seconds (or `off`)")),
    }
}

/// `FV_SERVE_RETIRE_MB`'s default: 1 GiB, about ten times a worker's RSS after the 1,024 deps
/// functions of the serve measurement (109 MB), so up to `FV_JOBS` typical workers stay idle.
pub const DEFAULT_SERVE_RETIRE_MB: u64 = 1024;

/// `FV_SERVE_RETIRE_MB`: MiB; unset: [`DEFAULT_SERVE_RETIRE_MB`].
pub fn parse_serve_retire_mb(v: Option<&str>) -> Result<u64, String> {
    match v.map(str::trim) {
        None | Some("") => Ok(DEFAULT_SERVE_RETIRE_MB),
        Some(s) => s.parse().map_err(|_| format!("FV_SERVE_RETIRE_MB={s}: not a number of MiB")),
    }
}

impl Config {
    pub fn lean_backend(&self) -> PathBuf {
        self.root.join(".lake/build/bin/lean-backend")
    }
    pub fn data_export(&self) -> PathBuf {
        self.root.join("rust/target/release/clif-data-export")
    }
    pub fn decode(&self) -> PathBuf {
        self.root.join(".lake/build/bin/clif-decode")
    }

    /// Whether the inputs of `cargo fv link-proof` (and of the binary check) are kept.
    pub fn keep_link(&self) -> bool {
        self.keep_temps || self.bin_check
    }

    /// Whether a function `lean-backend` compiles but cannot verify keeps cg_clif's code: with
    /// `--lean-link` (the region holds verified code only) and in plain mode, whose executables
    /// then hold Lean-compiled code only where a per-function theorem covers it. Unverified Lean
    /// code in an executable is not the proven program, so the binary check stopped on it for the
    /// whole executable (#1169; ark-bn254's debug test executable: 2 functions over the validation
    /// budget, 14,739 functions uncovered); with cg_clif's code it is outside the program, as
    /// every fallback is.
    pub fn keeps_unverified(&self) -> bool {
        self.lean_link || self.mode == Mode::Plain
    }

    /// Whether an executable of rustc kind `kind` (`bin` or `test`, [`crate::report::UnitReport::kind`])
    /// gets the region and the binary check (`--exe-kind`).
    pub fn links_exe(&self, kind: &str) -> bool {
        self.exe_kind.as_deref().is_none_or(|k| k == kind)
    }

    /// The environment `fv-rustc` reads.
    pub fn to_env(&self) -> Vec<(String, String)> {
        let members = self.members.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join("\n");
        vec![
            ("FV_ROOT".into(), self.root.display().to_string()),
            ("FV_MODE".into(), self.mode.name().into()),
            ("FV_MEMBERS".into(), members),
            ("FV_MEMBERS_ONLY".into(), if self.members_only { "1" } else { "0" }.into()),
            ("FV_DEP_SKIP".into(), self.skip_deps.join("\n")),
            ("FV_REPORT_DIR".into(), self.report_dir.display().to_string()),
            ("FV_TMP_DIR".into(), self.tmp_dir.display().to_string()),
            ("FV_RUST_LLD".into(), self.rust_lld.display().to_string()),
            ("FV_OBJCOPY".into(), self.objcopy.display().to_string()),
            ("FV_AR".into(), self.ar.display().to_string()),
            ("FV_JOBS".into(), self.jobs.to_string()),
            ("FV_KEEP_TEMPS".into(), if self.keep_temps { "1" } else { "0" }.into()),
            ("FV_BIN_CHECK".into(), if self.bin_check { "1" } else { "0" }.into()),
            ("FV_TRAP_REPLACED".into(), if self.trap_replaced { "1" } else { "0" }.into()),
            ("FV_LEAN_LINK".into(), if self.lean_link { "1" } else { "0" }.into()),
            ("FV_LEAN_LINK_VERIFIED".into(), if self.lean_link_verified { "1" } else { "0" }.into()),
            ("FV_LEAN_LD".into(), if self.lean_ld { "1" } else { "0" }.into()),
            ("FV_FN_TIME_LIMIT".into(), self.fn_time_limit.to_string()),
            ("FV_MIDVAL".into(), if self.midval { "1" } else { "0" }.into()),
            ("FV_BACKEND_SERVE".into(), if self.backend_serve { "1" } else { "0" }.into()),
            ("FV_SERVE_RETIRE_MB".into(), self.serve_retire_mb.to_string()),
            ("FV_EXE_KIND".into(), self.exe_kind.clone().unwrap_or_default()),
            (
                "FV_PKG_SKIP".into(),
                self.pkg_skip.iter().map(|(d, p)| format!("{}\t{p}", d.display())).collect::<Vec<_>>().join("\n"),
            ),
        ]
    }

    /// `None` when `FV_ROOT` is unset: fv-rustc was not started by `cargo fv`.
    pub fn from_env() -> Option<Result<Config, String>> {
        std::env::var_os("FV_ROOT")?;
        Some((|| {
            let mode = var("FV_MODE")?;
            Ok(Config {
                root: var("FV_ROOT")?.into(),
                mode: Mode::parse(&mode).ok_or(format!("FV_MODE: unknown mode {mode}"))?,
                members: var("FV_MEMBERS")?.lines().filter(|l| !l.is_empty()).map(PathBuf::from).collect(),
                members_only: var("FV_MEMBERS_ONLY")? == "1",
                skip_deps: var("FV_DEP_SKIP")?.lines().filter(|l| !l.is_empty()).map(String::from).collect(),
                report_dir: var("FV_REPORT_DIR")?.into(),
                tmp_dir: var("FV_TMP_DIR")?.into(),
                rust_lld: var("FV_RUST_LLD")?.into(),
                objcopy: var("FV_OBJCOPY")?.into(),
                ar: var("FV_AR")?.into(),
                jobs: var("FV_JOBS")?.parse().map_err(|_| "FV_JOBS: not a number".to_string())?,
                keep_temps: var("FV_KEEP_TEMPS")? == "1",
                bin_check: var("FV_BIN_CHECK")? == "1",
                trap_replaced: var("FV_TRAP_REPLACED")? == "1",
                lean_link: var("FV_LEAN_LINK")? == "1",
                lean_link_verified: var("FV_LEAN_LINK_VERIFIED")? == "1",
                lean_ld: var("FV_LEAN_LD")? == "1",
                fn_time_limit: var("FV_FN_TIME_LIMIT")?.parse().map_err(|_| "FV_FN_TIME_LIMIT: not a number".to_string())?,
                midval: var("FV_MIDVAL")? == "1",
                backend_serve: var("FV_BACKEND_SERVE")? == "1",
                serve_retire_mb: var("FV_SERVE_RETIRE_MB")?
                    .parse()
                    .map_err(|_| "FV_SERVE_RETIRE_MB: not a number".to_string())?,
                exe_kind: Some(var("FV_EXE_KIND")?).filter(|k| !k.is_empty()),
                pkg_skip: var("FV_PKG_SKIP")?
                    .lines()
                    .filter_map(|l| l.split_once('\t').map(|(d, p)| (PathBuf::from(d), p.to_string())))
                    .collect(),
            })
        })())
    }

    /// The `package.metadata.fv.skip` patterns of the package being compiled.
    pub fn skip_patterns(&self) -> Vec<String> {
        let Some(dir) = std::env::var_os("CARGO_MANIFEST_DIR") else { return vec![] };
        let dir = Path::new(&dir).canonicalize().unwrap_or(PathBuf::from(&dir));
        self.pkg_skip.iter().filter(|(d, _)| *d == dir).map(|(_, p)| p.clone()).collect()
    }

    pub fn is_member(&self, manifest_dir: &Path) -> bool {
        let d = manifest_dir.canonicalize().unwrap_or(manifest_dir.to_path_buf());
        self.members.iter().any(|m| *m == d)
    }

    /// Whether a non-member package (by its Cargo package name) is compiled by us.
    pub fn compiles_dep(&self, package: &str) -> bool {
        !self.members_only && !self.skip_deps.iter().any(|s| s == package)
    }
}
