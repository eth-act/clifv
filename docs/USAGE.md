# `cargo fv`: building Rust crates with the Lean backend

`cargo fv build|run|test` works like the corresponding cargo command, but the functions of
your crate **and of its dependencies** are compiled by the all-Lean CLIF → AArch64 backend of
this repository. The Rust frontend is rustc_codegen_cranelift (cg_clif): it lowers Rust to
CLIF, and for every function of every crate compiled for the target (the workspace members
and all their dependencies: registry, git and path packages) the Lean backend compiles that
CLIF again. Only std (the prebuilt standard library, unless `--build-std`) and the host-side
code that is not part of the program (build scripts, proc macros) are not. The Lean code replaces cg_clif's code
for that function. Functions the Lean backend cannot compile keep cg_clif's code
(**fallback**), so the build never fails because of the Lean backend. After each build,
`target/fv-report.json` and a summary on stderr list every function as one of:

* **verified**: compiled by the Lean backend, and `lean-backend` named the per-function
  theorem that covers it after deciding every premise of that theorem that is a fact about the
  compiled objects (the report gives the theorem per function and the count per theorem; which
  theorem for which function, and the hypotheses about the run that no tool decides: *What is
  verified, and what is not*);
* **compiled, unverified**: compiled by the Lean backend but outside the theorem (the reason
  is given, e.g. any function under `--opt`); only under `--opt` and `--opt-proven-only`
  without `--lean-link`: in plain mode and with `--lean-link` such a function (e.g. one over the
  validation budget, see *What is verified, and what is not*) keeps cg_clif's code and is a
  fallback with the reason `unverified (…): cg_clif's code kept`, so that an executable holds
  Lean-compiled code only where a theorem covers it (the binary check stops on Lean code
  outside the proven program);
* **fallback**: cg_clif's code (the reason is given).

```
$ cd examples/deps && cargo fv test
   Compiling deps-demo v0.1.0 (…/examples/deps)
cargo fv report — aarch64-unknown-linux-musl debug profile, mode plain
  verified = compiled by the Lean backend inside the per-function theorem lean-backend names, every checkable premise of which it decided on the code it emitted (run and environment hypotheses stay premises: docs/contracts/e2e.md); per theorem below
  package                kind  crate root             functions  verified unverified  fallback   Lean in exe
  deps-demo              test  tests/crates.rs             2358      2338          0        20         19808
  …
  regex-automata         dep   src/lib.rs                  5039      5039          0         0
  serde_json             dep   src/lib.rs                  1177      1127          0        50
  …
  your crate(s)                                            4056      4028          0        28
  dependencies                                            16965     16793          3       169
  total                                                   21021     20821          3       197
  std (not compiled by us: prebuilt std/core/alloc rlibs, plus compiler_builtins and musl libc)
  verified functions by theorem:
    …  E2E.backend_correct_final_cleanup
    …  E2E.backend_correct_pass_cleanup (T := Opt.ConstPhi.run)
    …  E2E.backend_correct_pass_semantic_return_pins (T := Opt.ConstPhi.run)
    …  E2E.backend_correct_world_niX_semantic_return_pins
    …
  exe deps-demo (test tests/crates.rs): 21682 functions: Lean 19808 (your crate(s) 3052, dependencies 16756), cg_clif fallback 142, std (prebuilt) 1732, other not compiled by us 0
  …
cargo fv: 20824 of 21021 functions compiled by the Lean backend (20821 verified): your crate(s) 4028 of 4056 (4028 verified), dependencies 16796 of 16965 (16793 verified); report: …/target/fv-report.json
cargo fv: verified functions by theorem: … E2E.backend_correct_final_cleanup; … E2E.backend_correct_world_niX_semantic_return_pins; …
     Running unittests src/lib.rs (…)
test tests::perms ... ok
…
```

## Install

This host is x86_64 Linux. The binaries are static `aarch64-unknown-linux-musl` executables,
and they run under `qemu-aarch64-static`.

1. The pinned nightly with the `rustc-dev` component (to build cg_clif, step 5) and the musl
   target:
   ```
   rustup toolchain install nightly-2026-09-26 \
       --component rustc-dev --target aarch64-unknown-linux-musl
   ```
2. `qemu-aarch64-static` on `PATH`. With `--panic-abort`, `cargo test` of a `should_panic`
   test needs the binfmt_misc registration too: the test harness then runs the test in a child
   process (`/proc/sys/fs/binfmt_misc/qemu-aarch64`, from the `qemu-user-static` package).
   Ubuntu 26.04 has no `qemu-user-static` package: `qemu-user`'s binaries are static but named
   `qemu-aarch64`, so install it (`sudo apt install qemu-user qemu-user-binfmt`) and link
   `qemu-aarch64-static` to `/usr/bin/qemu-aarch64` in a `PATH` directory. Without root:
   ```
   apt-get download qemu-user && dpkg-deb -x qemu-user_*.deb ~/qemu-root
   ln -s ~/qemu-root/usr/bin/qemu-aarch64 ~/.local/bin/qemu-aarch64-static
   ```
3. LLVM 18 binutils (`/usr/lib/llvm-18/bin/llvm-objcopy`, `llvm-ar`; the gates also use its
   `llvm-mc`, `LLVM_MC` overrides) and `clang` (the gates' aarch64 test drivers).
4. The repository's tools, built once from the repository root:
   ```
   FV_MEMCAP=16G scripts/memcap.sh lake build lean-backend clif-decode
   cd rust && FV_MEMCAP=16G ../scripts/memcap.sh cargo build --release \
       -p cargo-fv -p clif-data-export -p lean-regalloc
   export PATH=$PWD/target/release:$PATH      # cargo-fv and fv-rustc
   ```
   `cargo-fv` finds `lean-backend`, `clif-decode`, `clif-data-export` and `lean-regalloc`
   through the checkout it was built from (`FV_ROOT` overrides this). Register allocation is
   regalloc2's, as in Cranelift (`lean-backend`'s default allocator, the untrusted
   `lean-regalloc`; every allocation is validated by the Lean checker, docs/contracts/regalloc.md;
   without `lean-regalloc` every function gets the spill allocation). `cargo install --path
   rust/crates/cargo-fv` also works: it installs both binaries, and they still use that checkout.
5. cg_clif with this repository's patch, built once from the nightly's own sources (network
   access, the `rustc-dev` and `rust-src` components, about 40 s per variant):
   FV_MEMCAP=16G scripts/memcap.sh scripts/build-cg-clif.sh
   ```
   The patch (`scripts/patches/cg-clif-extnames.patch`) makes cg_clif write, after every CLIF
   dump, which symbol each external name of the function denotes (its external-name table and
   the module's declarations, docs/contracts/frontend.md §2); `cargo fv` reads the identities
   from there. The script writes `target/cg_clif/unwind/librustc_codegen_cranelift.so` (with
   cg_clif's `unwinding` feature: landing pads, for panic=unwind) and
   `target/cg_clif/abort/librustc_codegen_cranelift.so` (without, for `--panic-abort`) in the
   checkout; `cargo fv` uses the one for the build's panic strategy (see *Panics and
   unwinding*) and stops with an error when it is missing. The shipped
   `rustc-codegen-cranelift-preview` writes no tables and cannot be used.
   The script also prepares the standard library's sources for `--build-std`
   (`target/cg_clif/std-src/library`: the toolchain's `rust-src` with cg_clif's own
   `patches/*-stdlib-*.patch`, which remove the 128-bit atomic types cg_clif cannot compile;
   docs/plans/std.md).
6. Optional, on a shared machine: cap all clifv builds together. `scripts/memcap.sh` puts every
   build scope in the systemd user slice `clifv.slice` (`FV_SLICE` overrides the name); give
   that slice a total limit once:
   ```
   mkdir -p ~/.config/systemd/user
   printf '[Slice]\nMemoryAccounting=yes\nMemoryHigh=96G\nMemoryMax=100G\nMemorySwapMax=0\n' \
       > ~/.config/systemd/user/clifv.slice
   systemctl --user daemon-reload && systemctl --user start clifv.slice
   ```
   Then a runaway build kills a clifv module (the serial scheduler retries it) instead of the
   kernel's OOM killer picking any process on the machine. Without the unit file the slice has
   no limit and each build is capped only by its own `FV_MEMCAP`. `scripts/lake-serial-build.py`
   reads the slice's MemoryHigh and starts a module only if its recorded peak still fits under it
   (minus 4 GB), so concurrent schedulers queue instead of pushing the slice into reclaim, where
   systemd-oomd kills whole scopes; a module killed that way is retried at the same cap, a module
   killed at its own cap at twice the cap. Building many modules with the shared cache
   (`FV_LAKE_CACHE`): the scheduler checks all modules in one `lake build --no-build` and builds
   only those out of date; a module another worktree is building at the moment is restored from
   the cache when that build ends instead of being built twice (docs/TO-PROVE.md §7).
   `scripts/fetch-lake-cache.sh` fills `FV_LAKE_CACHE` with CI's build of the newest main commit
   your checkout contains (the full gate's `lake-full` artifact, ~7 GB, kept 14 days), so a fresh
   worktree builds only what differs from it.

## Usage

```
cargo fv build [--release] [cargo options]
cargo fv run   [--release] [cargo options] [-- program args]
cargo fv test  [--release] [cargo options] [-- test-harness args]
cargo fv report [--functions] [--json]
cargo fv link-proof [--exe SUBSTR]… [--crate NAME] [--out DIR] [--prune] [--lean FILE --module NAME] [--entries a,b]
```

Options of `cargo fv` (all other options go to cargo unchanged):

| option | effect |
|---|---|
| `--opt` | run the Lean mid-end with every rule. Most simplify rules are unproven, so no function is reported verified. |
| `--opt-proven-only` | run the Lean mid-end (`Opt.optimizeExe`) with the proven rule set; verified = inside `E2E.backend_correct_opt_exe` (`call_indirect` and `try_call` included; `i128` functions `E2E.backend_correct_legal_opt`). With `--lean-link`: `lean-link --opt`, the optimising executable compiler `Link.DeadCleanup.compileExeOpt` (`…compileExeOpt_correct{,_peak,_sourceCp,_source_peakCp}`; `--lean-link` is refused with `--opt`) |
| `--no-fallback` | fail (exit 1, before running anything) unless every function of every workspace member runs Lean code (dependencies may keep fallbacks, e.g. float code; the report lists them) |
| `--trap-replaced` | overwrite cg_clif's code of every Lean-compiled function (members and dependencies) with `udf` traps (see *Checking that the Lean code runs*) |
| `--members-only` | only the workspace members go through the Lean backend; dependencies are plain cg_clif (the behaviour before agent/fv-deps; own target directory) |
| `--keep-temps` | keep the per-codegen-unit work directories (`target/fv/<mode>/tmp/`), with what `cargo fv link-proof` needs: per function cg_clif's dump whose decoding `lean-backend` compiled (copied into `c.clif/`), the register allocator's answers for it (`lean-backend` writes them to `$FV_RA_OUT`, in `lean-regalloc`'s schema), the unit's data objects (`data.clif`), the merge's linked names and the object's local symbols (`fv-link.json`), per executable the link map |
| `--panic-abort` | build with `-Cpanic=abort -Zpanic-abort-tests` (the pre-unwinding behaviour; the patched cg_clif without its `unwinding` feature; own target directory; the configuration of the binary-level theorem: no unwinding through Lean frames) |
| `--no-binary-check` | skip the per-executable binary check (see *The executable as a whole*); without it the build keeps what the check reads (the per-function CLIF and allocator answers, `fv-link.json`, the link maps; not the objects) in `target/fv/<mode>/tmp/` |
| `--lean-link` | the Lean linker writes the Lean-compiled code of every executable (L2b, docs/research/lean-linker.md): the codegen units keep cg_clif's object (our functions weak), each executable gets the Lean code as one region (`.text.fvlean`; the Lean static linker `lean-ld` links the rest around it, rust-lld with `--rust-lld` or when `lean-ld` rejects the inputs) whose bytes `lake exe lean-link` computes with one of its executable compilers and writes into the executable. It tries the routes in a fixed order (section "The executable compiler" below) and prints the compiler that wrote the region (`written by …`) and the theorems that cover it (`coverage: …`, also recorded as `binary.lean_link` in the report and printed as `cargo fv: lean-link …: covered by …`), with no per-crate proof (L1, L1f). On the gate's executables the routes are the ABI-aware route `Link.ReturnPinCompilerWith.attempt` (fv-demo, survey; `attempt_correct`, `attempt_correct_depth`), the typed Stock route `Link.SemanticCompilerWith.attemptT` (deps, std, the typed survey crates; `attemptT_correct{,_depth,_peak}`) and `Link.SemanticCompilerWith.compileWithRoutes` (`attempt_correct{,_depth,_peak}`); the plain executable compiler `Link.DeadCleanup.compileExe` (`compileExe_correct`, `…_correct_peak`, totality `compileExe_total_reach_input`) writes an executable only when none of those routes applies. For a program in the source domain `SrcScopeB` each route names its `…_sourceCp`/`…_source_peakCp` theorems (the bundle's program, before the `i128` legalisation and constant-phi removal; #1052), the typed Stock route since #1100 (`attemptT_correct_source{,_peak}Cp`; before, its line said only `about the legalised program`). On a program outside `InScopeP` it prints the failing conditions and links with `Link.DeadCleanup.leanLink` alone (`written by Link.DeadCleanup.leanLink`, `coverage: none`): the crate's linker facts and the code part of the binary facts are then still theorems (`Link.leanLink_linkerOk`, `Link.leanLink_code`). The facts about rust-lld's output (headers, cg_clif's data objects, the symbol table, the region's segment) are `leanLink`'s checks (`Link.binOk_leanLink`). Unverified functions, and self-calling functions that take their own address, keep cg_clif's code. Needs `lake build lean-link`; implies `--keep-temps`; own target directory |
| `--verified` | with `--lean-link`: fail closed. An executable whose Lean-compiled part is outside the source domain `SrcScopeB` or the input conditions `InScopeP` is a link error (`lean-link … --verified` names the failing functions and conditions and does not write it) instead of the bare-linker fallback, so every executable the build writes is covered by the theorems its `coverage:` line names: those of the route that wrote it (above), with the source theorems `…_sourceCp{,_peak}` on every route (on the typed Stock route `attemptT` since #1100), and on the `compileExeT` route through the frontend `Front.bundle_correct_rawTCp`, `Front.bundle_correct_raw_peakTCp` (cg_clif's program through constant-phi removal, #1088). Totality is claimed only on the `compileExe`/`compileExeT`/`compileExeT3` routes (`Link.DeadCleanup.compileExe_total_reach_input` on `InScopeIn`); the Stock routes, which write the gate's executables, have no totality theorem, and `lean-link` says so. Functions failing only a per-function condition (`lean-link`'s `--verified: exclude:` line) are left out of the region and the executable is linked again (they keep cg_clif's code, outside code like a fallback; list in `target/fv/<mode>/tmp/exclude-<tag>.txt`, count in the report's `lean-link` line). Combine with `--no-fallback` to also require every member function in the Lean region. Own target directory |
| `--lean-ld` | link every executable with the Lean static linker `lake exe lean-ld` (`Link.Ld.link`, docs/research/lean-linker.md §6) instead of rust-lld (the default with `--lean-link`): resolution, `--gc-sections`, layout, GOT, TLS relaxation, `.eh_frame_hdr` and the ELF writer in Lean; no debug sections are written. rust-lld still performs relocatable links (`ld -r`) and links an executable whose inputs `lean-ld` rejects (reported). With `--lean-link`, `lean-ld`'s output is the `file0` that `compileExe` checks; `Link.Ld.file0OkB_ld` proves `file0OkB` of it from the link spec's conditions on `lean-ld`'s plan (`Plan.specOkB`), so `Link.DeadCleanup.compileExe_total_ld` needs no check of the linker's output; `lean-link --ld` links again and decides `Plan.specOkB` against the executable's link spec, printing `lean-ld's plan meets the link spec` and adding `…_total_ld` to the `--verified` totality note. Needs `lake build lean-ld`. Own target directory |
| `--rust-lld` | with `--lean-link`: link with rust-lld instead of `lean-ld` (the outside part's facts are then only `leanLink`'s checks of rust-lld's output, `file0OkB`) |
| `--build-std` | compile the standard library like a dependency (cargo `-Zbuild-std=std,panic_unwind`, `panic_abort` with `--panic-abort`; cargo adds `test` for test harnesses) from the sources `scripts/build-cg-clif.sh` prepares: every std crate (std, core, alloc, test, proc_macro, panic_unwind and std's dependencies such as hashbrown, gimli, object) goes through cg_clif and the Lean backend; compiler_builtins stays on LLVM (cg_clif cannot compile its `f128` code) and musl libc prebuilt. The report counts the std crates as a third group (`std`); own target directory (`-std`). Measurements and limits (with `--lean-link --verified` some std/test functions fail a per-function condition and are left out of the region: a condition of `InScopeIn` on the integer routes, on the typed Stock route `attemptT`, which writes std's executables, its typed checks `okRWithTSR` (#753: a vtable `blr` is checked for its shape, its registers are the entered function's by the register guard of the world theorems); `lean-link` takes ~12 min and the binary check hours on the ~30k-function region, `--no-binary-check` skips it): docs/plans/std.md |
| `--exe-kind bin\|test` | only the executables of this kind (`bin`: binaries; `test`: test harnesses) get the executable-level work: the region with `--lean-link` and the binary check. The build's other executables are linked from their objects alone (cg_clif's code with `--lean-link`) and left without the execute bit, so a test that starts one fails; they print `cargo fv: executable PATH: deferred (--exe-kind …)` and are not counted as checked. cargo fv refuses a command that would run the deferred kind (`cargo fv run --exe-kind test`, `cargo fv test --exe-kind bin` without `--no-run`). For one executable per job: `cargo test --test T` builds the package's binaries too (for `CARGO_BIN_EXE_*`), so the CI deps line runs its `--test` jobs with `--exe-kind test` and one more job of the same command with `--no-run --exe-kind bin` (same units, same executable paths) for the binaries; `scripts/gate-line-check.py --merge` requires every deferred executable to be checked by another job and fails a deferred one in a single run. Part of the build's stamp: changing it rebuilds every target crate |

`cargo fv report` prints the summary of the last build again. `--functions` lists every
function with its status and reason, and `--json` prints `target/fv-report.json`.

Environment variables:

| variable | effect |
|---|---|
| `FV_JOBS` | `lean-backend` runs at a time in the whole build, across all crates cargo compiles in parallel (default: number of CPUs; file-lock slots in `target/fv/<mode>/tmp/slots/`) |
| `FV_BACKEND_SERVE` | `0`: one `lean-backend` process per function. Default: each `fv-rustc` process sends its functions to long-lived `lean-backend --serve` workers, which run the same code as a process of their own without its start (the protocol: `FVTest/Backend/Main.lean`); same outputs, exit statuses and messages. A worker past `FV_FN_TIME_LIMIT` or that dies is replaced; a `lean-backend` without `--serve` gets processes. Bound: an `fv-rustc` process has at most `FV_JOBS` workers (one per compile thread); after each run its idle workers are stopped, oldest first, while their peak RSS (`VmHWM`) sums to more than `FV_SERVE_RETIRE_MB`, so the idle workers of one `fv-rustc` process hold at most that much; it stops them all once the crate's functions are compiled |
| `FV_SERVE_RETIRE_MB` | the peak RSS in MiB the idle `lean-backend --serve` workers of one `fv-rustc` process may hold together (default 1024; an idle worker keeps the memory of the largest function it compiled, so one whose peak exceeds it is stopped after its run) |
| `FV_LINK_CHECK_JOBS` | binary checks (`link-check`) of linked executables run at a time after the build (default 2); results print in executable order |
| `FV_FN_TIME_LIMIT` | watchdog on one function's `lean-backend` run, in seconds (default 7200; `0` or `off`: none). A run over it is killed and the build **fails** with the function's name and how to skip it (`skip` below or `FV_SKIP`); never a fallback, so what is verified does not depend on the machine's load (#1074) |
| `FV_SKIP_DEPS=a,b` | dependency packages (Cargo package names) that keep plain cg_clif |
| `FV_SKIP=pat,…` / `FV_ONLY=pat,…` | debugging: functions whose symbol or Rust path contains a pattern fall back / only those are compiled |
| `FV_TOOLCHAIN` | the nightly (default `nightly-2026-09-26`) |
| `FV_CG_CLIF` | the codegen backend: a cg_clif `.so` built with the patch of `scripts/build-cg-clif.sh` (default: `target/cg_clif/unwind/librustc_codegen_cranelift.so` of the checkout, with `--panic-abort` `target/cg_clif/abort/…`); `cranelift` (the shipped one) is an error, it writes no external-name tables |
| `FV_ROOT` | the repository checkout with the tools |
| `FV_OBJCOPY`, `FV_AR`, `FV_RUST_LLD` | tool paths |
| `FV_STD_SRC` | the library source tree for `--build-std` (default `target/cg_clif/std-src/library` of the checkout) |
| `CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUNNER` | the runner (default `qemu-aarch64-static`) |

Per package, `Cargo.toml` can keep functions on cg_clif, and the workspace's packages can keep
whole dependencies on cg_clif:

```toml
[package.metadata.fv]
skip = ["interop::cg_clif_"]   # substrings of the symbol or the Rust path
skip-deps = ["ring"]           # dependency packages compiled by plain cg_clif
```

(`skip-deps` is read from every workspace member and from `[workspace.metadata.fv]`;
`FV_SKIP_DEPS` adds to it.)

Artifacts are in `target/fv/<mode>/aarch64-unknown-linux-musl/<profile>/…`, where `<mode>` is
`plain`, `opt`, `opt-proven-only`, or one of those with `-members` (`--members-only`), `-trap`,
`-abort`, `-leanlink` and/or `-verified`. Each configuration has its own target directory because cargo does not see
the Lean-side settings. For the same reason, `cargo fv` keeps a stamp per profile
(`target/fv/<mode>/fv-stamp.<profile>`) of the Lean tools (`lean-backend`, `clif-data-export`,
`clif-decode`, `fv-rustc`, the codegen backend `.so`), `FV_SKIP`, `FV_ONLY`,
`package.metadata.fv` (`skip`, `skip-deps`) and `FV_SKIP_DEPS`. When the stamp changes, it
deletes the profile's whole target-side output (`target/fv/<mode>/aarch64-unknown-linux-musl/<profile>/`,
members and dependencies, including their build-script runs) and the unit reports, so every
crate is compiled again with the new tools or settings. Host-side artifacts (build scripts,
proc macros, `target/fv/<mode>/<profile>/`) do not depend on the Lean side and stay.

### Report format

`target/fv-report.json` has one entry per compiled unit (a library, a binary, a test harness):
`package`, `crate_name`, `kind`, `src` (crate root), `dep` (true for a dependency: not a
workspace member), `counts`, and `functions`. Each function
has `symbol`, `instance` (the Rust item, from cg_clif's dump), `status` (`verified`,
`unverified` or `fallback`) and `reason`; a verified function also has `theorem` (the
per-function theorem `lean-backend` named for it, fully qualified, with the pass it composes as
`(T := …)` where there is one), `about` (`the source function`, or `the compiled function,
after …` naming the transformations the theorem does not compose; `, compiled from cg_clif's
optimised dump (.opt.clif)` for the `.opt.clif` retry) and, for a `try_call` function whose
unwinding is not covered, `normal_returns: true`. A verified or unverified function compiled from
its `.unopt.clif` while cg_clif optimised it has `unopt_input_opt_level` (the `opt_level` of its
dump's header, e.g. `speed_and_size`; *Optimised builds*). `counts` (per unit and in the totals)
has `unopt_input_optimised` (how many such functions) and
`by_theorem`: the verified functions per theorem, keyed by the theorem name, with
` (about the compiled function)` appended when `about` is not the source function and
` [normal returns only; unwinding trusted]` for `normal_returns` (its values add up to
`verified`). The top level has `totals` and its split into
`members` ("your crate(s)"), `deps` ("dependencies") and `std` (the standard library's crates,
only with `--build-std`, where their units have `std: true`; without it std is prebuilt and has
no function counts). Linked executables also have `binary`: how many function symbols in the
executable resolve to Lean-compiled code (members and dependencies), plus any check failures,
with `--lean-link` `lean_link` (the theorems covering the executable, `lean-link`'s
`coverage:`) and `lean_link_region` (the number of functions in the region `lean-link` wrote,
its own count: the `N function(s), … written by` line; cargo fv's line `--lean-link: the regions
lean-link wrote hold N function(s) …; X of the V verified functions are left out of a region` sums
it over the executables, and X is read from the executables' exclusion lists, which the links ran
without), and `origin`: the executable's functions (distinct addresses) attributed through
the link map
to Lean code of the members (`lean_members`), of the dependencies (`lean_deps`) or of the std
crates (`lean_std`, with `--build-std`), per package `lean_by_package` (with `--lean-link` the
region's functions by their symbol, from the unit reports), cg_clif code of a crate we compiled
(`cg_clif`: fallbacks and cg_clif-generated helpers without a CLIF dump), the prebuilt sysroot
or LLVM code (`prebuilt`: std, core, alloc unless `--build-std`, compiler_builtins, musl libc)
and other inputs (`other`: crates outside the scope with `--members-only`/skip-deps). In the
summary, dependency libraries are the rows of kind `dep` and std crates of kind `std`, followed
by the `your crate(s)` / `dependencies` / (`std (--build-std)`) / `total` rows, one `exe` line
per executable with that attribution (`Lean in exe per dependency`, `per std crate`), and the
unverified and fallback reasons by count, separately for your crate(s), the dependencies and
std; after the rows, `verified functions by theorem:` lists `totals.by_theorem` (cargo fv also
prints it as one line, `cargo fv: verified functions by theorem: N <key>; …`, after the
`… functions compiled by the Lean backend (V verified)` line).
The file covers the units of the last `cargo fv` command, fresh or rebuilt. The top-level
`mode` and `profile` say how the units were compiled (what "verified" refers to is per
function: `theorem`), and `panic` the panic strategy and the codegen backend (also the second
line of the summary).

## How it works

`cargo fv` runs cargo on the pinned nightly with `RUSTFLAGS=-Zcodegen-backend=<cg_clif>`
(see *Panics and unwinding*; `--panic-abort` adds `-Cpanic=abort -Zpanic-abort-tests`),
`--target aarch64-unknown-linux-musl`, `RUSTC_WRAPPER=fv-rustc`, `CARGO_INCREMENTAL=0`, the
linker `rust-lld` and the runner `qemu-aarch64-static`. First it runs a build (`cargo build`,
or `cargo test --no-run`) whose JSON artifact messages identify the units, then the report,
then `cargo run`/`cargo test` itself (everything is fresh by then).

`fv-rustc` passes every rustc invocation through unchanged, except codegen of a crate for the
target: rustc's `--target` is `aarch64-unknown-linux-musl`, it emits `link`, and the crate
type is `lib`/`rlib`/`bin` or a test harness. That covers the workspace members and every
dependency (cargo passes dependencies `--cap-lints`, `-C metadata`, `-C extra-filename`,
`-C embed-bitcode=no`, `--crate-type lib`: the unit is named `<crate><extra-filename>` like
its rlib, and the hashed mangling makes its symbol names unique). Not changed: host crates
(build scripts `build_script_build`, proc macros like `serde_derive`, and their own
dependencies, which cargo compiles without `--target`, for x86_64), dependencies excluded by
`--members-only`/skip-deps, and the standard library (prebuilt, compiled by LLVM). For a
crate it compiles it adds:

* `--emit=llvm-ir`: cg_clif then writes every function's CLIF to `<out-dir>/<unit>.clif/`
  (`<symbol>.unopt.clif`, the frontend's output before Cranelift's mid-end, which is what we
  compile; `<symbol>.opt.clif`, the function cg_clif's own code is compiled from, after the
  mid-end in an optimised build, see *Optimised builds*; plus `.vcode`).
  With a single codegen unit rustc afterwards tries to copy an `.ll` file that cg_clif never
  writes. `fv-rustc` recognises exactly that error, creates the empty file and runs rustc again.
* `-Csymbol-mangling-version=hashed`: v0 names of monomorphised iterator adapters are longer
  than the 255-byte file-name limit of those dump files.
* for executables and test harnesses, `-Clinker=fv-rustc`, so rustc runs `fv-rustc` in
  *linker mode* on the crate's objects before `rust-lld`.

Each codegen-unit object of such a crate (the `*.rcgu.o` members of a library's rlib after rustc,
or an executable's `*.rcgu.o` files at link time) then goes through this pipeline
(`rust/crates/cargo-fv/src/pipeline.rs`):

1. **Select**: the CGU's functions are the dumps whose symbol is a text symbol of the object
   (FuncIds `u0:N` are numbered per CGU, so a CGU is the unit of decoding).
2. **Decode**: `clif-decode` (Lean, `Front.decodeFn`, docs/contracts/frontend.md) reads each
   dump with the external-name table the patched cg_clif writes after it and replaces every
   external name — the function's own `u0:N`, callees `u0:N`, global values `userextnameJ`
   (`.LdataN` as `c_LdataN`, named statics, statics of other crates, thread-locals), libcalls
   — by the symbol cg_clif's module declared for it, then writes one CLIF file per function
   (header and printed function, checked to parse back). A dump that does not decode (no table,
   an undeclared name, a symbol that is no CLIF name) gets `X.clif.err`, and the function falls
   back with that reason. `clif-data-export` writes the object's data objects (`data.clif`, for
   `cargo fv link-proof`). Nothing is recovered from relocation order.
3. **Compile**: `lean-backend f.clif f.o` per function (`FV_JOBS` in parallel, in
   `lean-backend --serve` workers unless `FV_BACKEND_SERVE=0`). One function
   per file means every call is a call of an extern. The theorem covers extern calls through
   its callee contract, and a function the backend rejects does not make its callers fall
   back: their calls reach cg_clif's code for it. Functions with a landing pad (`try_call`)
   are compiled too (*Panics and unwinding*). Before the backend, `lean-backend` legalises
   `i128` and removes constant phis as Cranelift does (`Opt.ConstPhi.select`, #990); `link-check`
   and `lean-link` take the same decision (`FnInput.cp`), so they compile the same function.
4. **Safety net**: every symbol a Lean object references must be defined or referenced by
   cg_clif's object (or be a runtime helper: `mem*`, `__{u,}{div,mod}ti3`, all in every Rust
   executable). A reference to a symbol cg_clif's object neither defines nor references (in an
   optimised build, e.g. a `Location` of a panic path Cranelift's optimiser removed) makes
   `cargo fv` compile the function again from its `.opt.clif` dump, decoded the same way, and
   keep that result if it passes this check (its `about` then says so); otherwise the function
   falls back. A calling-convention guard (`abi_guard`)
   would send functions whose signature or callees' signatures are passed differently by
   the two backends to the fallback. Its list is empty now: the one mismatch found (sret)
   was fixed in the backend, see *Limitations*.
5. **Merge** (`llvm-objcopy`, `rust-lld -r`):
   * local symbols of cg_clif's object that Lean code defines or references are renamed to a
     unique name (`__fv_<tag>_<name>`) and made global, so the references bind across objects;
   * cg_clif's definitions of the Lean-compiled functions are made **weak**;
   * the Lean objects are linked together (`ld -r`), get the same renaming, and one local
     marker `__fvlean$<symbol>` per function at the start of its code;
   * `rust-lld -r --unique cg_clif.o lean.o`: each strong Lean definition wins over the weak
     cg_clif one. Relocations are symbol-based, so every call and every vtable or
     function-pointer slot in cg_clif's code and data now reaches the Lean code. cg_clif's
     copy stays behind as unreferenced code in its own section, and `--gc-sections` removes it
     from executables;
   * the renamed symbols and markers are made local again. The object's interface to the rest
     of the program (its global symbols) is unchanged, so rlibs, cargo's pipelining and the
     final link are unaffected;
   * check: each Lean-compiled symbol of the merged object has its marker's address. If not,
     the CGU is left as cg_clif wrote it and all its functions fall back.
   * data of the source program (#1154): a function compiled from its optimised dump (the
     mid-end validator, #1119) may no longer reference a data object that its unoptimised code
     references, for example the `Location` of a panic block Cranelift folded away. The
     executable theorems are about the program of the unoptimised dumps, whose data closure has
     that object. So each section of cg_clif's object holding such an object is marked
     `SHF_GNU_RETAIN`, and `--gc-sections` keeps it (rust-lld and `lean-ld` alike). The only
     cost is a few bytes of dead data, and no code byte changes. Without the mark, a unit
     whose `.data.rel.ro` had no other linked referrer lost the section, and `lean-link`'s
     `dataFastB` failed ("not in the link map").
   * unwind tables: each Lean object has its own `.eh_frame` (FDEs relocated against its
     `.text`), so the merged object has FDEs for the Lean code and cg_clif's FDEs for its own
     sections (which reference cg_clif's section symbols, never the Lean code). The linker
     drops the FDEs of the sections `--gc-sections` removes, and builds `.eh_frame_hdr`.

**Data identity.** Lean code uses cg_clif's own data symbols (the renamed `.LdataN` and named
statics) and never copies data. Every static, vtable, panic `Location` and string constant
therefore has exactly one address, shared by cg_clif's code, the Lean code and other crates.
`static` and `static mut` identity, vtable comparisons (`ptr::eq` on `dyn` pointers) and
interior mutability all behave as under plain cg_clif. The alternative, linking copies of the
`; data:` objects, would give statics a second address and was rejected for that reason.

**Runtime.** In a cargo build, `memcpy`/`memset`/`memmove`/`memcmp` come from musl, the
128-bit division helpers from compiler-builtins, and the panic entry points from core/std. The
freestanding `scripts/rust-clif/rust-runtime.c` of the corpus tests is not linked.

### Panics and unwinding

The default is Rust's: `panic=unwind`. A panic unwinds with the DWARF unwinder of std's
`panic_unwind` (libunwind), which needs call frame information for every frame it passes
and, for frames that must run code during unwinding, a landing pad and an LSDA.

* **Lean frames** carry `.eh_frame` rows (`FV/Backend/Unwind.lean`; the code never reads
  them). They follow Cranelift's aarch64 unwind info for the backend's own frame: CIE as
  Cranelift's (`zR`, code alignment 4, data alignment -8, return address x30, CFA = sp+0, FDE
  pointers pc-relative `sdata4`); after `stp x29, x30, [sp, #-16]!` CFA = sp+16 with x29 at
  CFA-16 and x30 at CFA-8, after `mov x29, sp` CFA = x29+16, after the prologue's `sub sp`
  CFA = sp + frameSize + 16 (S10c: unlike Cranelift the CFA is sp-based from there on; the
  body never moves sp, so it is the same CFA), and after each callee-save store
  `str xN/qN, [sp, #o]` (block 0, before any call) the register at CFA + o - 16 - frameSize.
  `pc_begin` is an `R_AARCH64_PREL32` against `.text`. No epilogue rows, as in Cranelift:
  unwinding starts only at call sites. The `.text` bytes are unchanged
  (`scripts/lean-backend-encode-check.sh`). Since S10c/S10d (#230, #231) the rows and the LSDA
  are proven against a decoder model (`FV/Unw/Dwarf.lean`; `unwindRows_frame`: the row at
  every call is the frame row; `callSites_ok`), and unwinding a frame through them restores
  the caller's registers under the unwinder/personality model `FV/Unw/Model.lean`
  (`Unw.restore_frame`, `Unw.unwind_call_restores`); the per-function theorem using them is
  S10e (`docs/plans/unwinding.md`).
* **Landing pads.** The shipped `rustc-codegen-cranelift-preview` of this nightly is built
  *without* cg_clif's `unwinding` feature: it drops cleanup blocks and compiles the
  `catch_unwind` intrinsic as a plain call, so it runs no `Drop` during unwinding and a
  `catch_unwind` in cg_clif-compiled code does not catch. `scripts/build-cg-clif.sh` builds the
  patched cg_clif with the feature (`target/cg_clif/unwind/`; the nightly's own cg_clif sources,
  commit from `rustc -vV`, against the `rustc-dev` component): it emits `try_call` with landing
  pads and LSDAs (`.gcc_except_table`), and `catch_unwind`/`Drop` behave as with LLVM. `cargo
  fv` uses it with panic=unwind (`FV_CG_CLIF` overrides).
* **Landing pads are Lean code** (agent/fv-trycall): functions with `try_call`/
  `try_call_indirect` are compiled: the call is a block terminator, the handler successors are
  the landing pads (payload in x0), and the object gets cg_clif's LSDA in `.gcc_except_table`
  and a `zLPR` CIE with `rust_eh_personality` (`lean-backend --personality`). Callees with the
  `tail`/`preserve_all` convention and exception-table `context` items are rejected
  (fallback); cg_clif emits neither.
* **`try_call` is verified for normal returns** (agent/trycall-proof, agent/trycall-contract):
  a function whose `try_call`s call externs is inside `E2E.backend_correct_final_cleanup` (the
  theorem `lean-backend` names, *What is verified*) for the path
  where every callee returns normally (the call, its results, the jump to the normal-return
  successor). **Since S10e (#232) its unwinding is verified too** when the unwinding theorem's
  checks pass (`E2E.backend_correct_final_cleanup_unwind_any`, the form `lean-backend` names:
  handler edges, payload, the frame
  unwound by the emitted CFI; docs/contracts/e2e.md, "`try_call` (the normal return)"). The
  report then counts it as plain **verified**. Otherwise it is labelled **`verified (normal
  returns; unwinding trusted)`** (counted among the verified functions, with a footnote giving
  how many there are). For such a function nothing is claimed about unwinding: the landing pads,
  the payload on the handler edges, the LSDA and the `.eh_frame` rows are trusted.
  `try_call_indirect` is verified the same way
  (agent/indirect-proof). A `try_call`'s callee may take stack-passed arguments
  (agent/last-unverified). Under `--opt-proven-only` `try_call` functions are verified too
  (`E2E.backend_correct_opt_exe`, S1; the earlier `E2E.backend_correct_opt_proven` covers
  `try_call`-free functions only); after `i128` legalisation `try_call` is covered
  (`E2E.backend_correct_legal`, with the mid-end `E2E.backend_correct_legal_opt`),
  `try_call_indirect` is not.
  Between agent/callee-fix and agent/trycall-contract (2026-10-02) these functions were reported
  **compiled, unverified** (`try_call: callee contract CalleeTryOk not yet satisfiable (theorem
  vacuous)`): the callee contract `CalleeTryOk` fixed the exception payload registers x0/x1 to
  `X.call`'s world, which a callee that does not write them cannot meet. They are now dead on the
  normal return (havocked there; the register-allocation checker forgets them on that edge only)
  and `CalleeTryOk` constrains only the results (docs/contracts/e2e.md, "`try_call` payload
  registers"), with a witness (`E2E.backend_correct_final_try_witness`).
* **Indirect calls are verified** (agent/indirect-proof): functions with `call_indirect`,
  `func_addr` (vtables, `fn` pointers, `dyn` dispatch) and `try_call_indirect` are inside
  `E2E.backend_correct_final` when the indirect calls have plain/`sret` signatures (otherwise
  "indirect call with a special-purpose parameter other than one sret pointer"); since S5
  (#29) their parameters beyond x0..x7 are stack-passed arguments, as for `call`. Calls are interpreted in a function-free activation program
  under `XCallsIndOk`/`XCallsOk`; the linking theorem supplies the contracts for compiled
  program callees, including the caller itself. Under `--opt-proven-only` `call_indirect`
  functions are verified too (`E2E.backend_correct_opt_exe`, S1; the mid-end's simulation
  models indirect calls; its well-formedness check still rejects them, so such functions only
  get unreachable-block removal); after `i128` legalisation a `call_indirect` without `i128`
  operands is covered.
* **Recursion**: `cargo fv` compiles the original self-call directly, without an extern alias
  or a renamed copy of the function. Taking one's own function address is supported too.
  Recursive calls use the same per-activation callee contracts as other calls
  (`docs/contracts/e2e.md`, "Calls of the function itself"). This does not supply an
  unbounded stack: `compileExe_correct` requires no reachable call cycle, `compileExe_correct_peak`
  (and `…_source_peak` on the original `i128` program) `frameDrop + D·d` bytes for a run of call
  depth `d`.
* `--panic-abort` restores the previous behaviour (`-Cpanic=abort -Zpanic-abort-tests`, each
  test in a child process). It uses the patched cg_clif built without the `unwinding` feature
  (`target/cg_clif/abort/`): under panic=abort the unwinding build turns every call that may
  unwind into a `try_call` with a terminate edge (rustc's `abort_unwinding_calls`), which would
  fall back.

## Checking that the Lean code runs

* **Binary check** (automatic): after linking an executable, `fv-rustc` looks up every
  `__fvlean$<symbol>` marker in the executable's symbol table and checks that `<symbol>` has
  the same address, i.e. that the linked program calls the Lean code. The markers of the
  dependencies' Lean-compiled functions are in their rlibs, so they count too. The count is
  the "Lean in exe" column; the `exe` lines split it per crate through the link map (`Lean in
  exe per dependency`). A mismatch makes `cargo fv` exit 1 (it would be a bug in cargo fv).
* `--trap-replaced` overwrites cg_clif's (dead) code of every Lean-compiled function, members
  and dependencies, with `udf` traps in the objects, so executing it would crash. The tests
  pass with it, and `--gc-sections` drops those bodies from the executables anyway.
* **Which Lean code ran**: `scripts/fv-exec-trace.py EXE [args]` runs an executable built with
  `--keep-temps` (whose link map stays in `target/fv/<mode>/tmp/link-<tag>.map`) under
  `qemu-aarch64-static -d exec,nochain` and counts, per crate, the Lean-compiled functions
  (marker at the address) and the other functions the run executed. For examples/deps see
  *Dependencies* below.
* `--no-fallback`: every function of the workspace members must be Lean-compiled.
* `examples/compare.sh DIR`: `cargo test` with LLVM (under qemu) against `cargo fv test`,
  test by test. `BASELINE=cg_clif` compares against plain cg_clif instead (the same backend
  and panic strategy `cargo fv` uses).

## What is verified, and what is not

* **verified** = the function's machine code (Lean backend, register allocation checked by
  the Lean checker, Lean encoder) refines its CLIF under the per-function theorem `lean-backend`
  names for it (`theorem` in the report), and `lean-backend` decided, on the objects it emitted,
  every premise of that theorem that is a fact about the function and its compiled code
  (`FVTest/Backend/FnVerdict.lean`; a failing one makes the function **compiled, unverified**
  with that premise as the reason; until #1098 the report named `E2E.backend_correct_final` for
  every function and `FormsCovered` was not decided, #1099). With dead cleanup (the default;
  without it the names without `_cleanup`, the typed ones `finalT`/`finalTC`/`finalTCF`):

  | path of the function | theorem named | decided by `lean-backend` |
  | --- | --- | --- |
  | Stock routes (no `--opt`, no `try_call` in the CLIF file), integer (subset E) | `E2E.backend_correct_world_niX_semantic_return_pins`; where a transformation changed the function, composed with it (#1100, `FV/E2E/SemanticReturnPinsPass.lean`): `backend_correct_pass_semantic_return_pins (T := Opt.ConstPhi.run)` (constant-phi removal), `backend_correct_legal_wide_semantic_return_pins` (`i128` legalisation), `backend_correct_legal_pass_wide_semantic_return_pins` (both) | `unverifiedReason?` (`InSubset`), the route's lowering validator, `prepCheck`, `checkAlloc`, `formsCoveredB`, `lowerRFunc`, emission, layout; `Opt.Legal.checkW`; `Opt.ConstPhi.keeps` and `Backend.verifiable` of the function before the pass |
  | legacy (a file with a `try_call`; `--opt-proven-only`), integer | `E2E.backend_correct_final_cleanup`; where a transformation changed the function, composed with it: `backend_correct_pass_cleanup (T := Opt.ConstPhi.run)` (constant-phi removal), `backend_correct_legal_wide_cleanup` (`i128` legalisation), `backend_correct_legal_pass_wide_cleanup`, `backend_correct_opt_exe_cleanup`, `backend_correct_legal_opt_wide_cleanup` (the mid-end) | `InSubset`, `lowerFunction`, `lowerCheck`, `prepCheck`, `checkAlloc`, `formsCoveredB`; `Opt.Legal.checkW`; `Opt.ConstPhi.keeps` and `InSubset` of the function before the pass; the proven rule sets |
  | typed (outside subset E: floats, typed `call`s) | `E2E.backend_correct_final_cleanupT`, `E2E.backend_correct_world_cleanupTC`, `E2E.backend_correct_world_cleanupTCF` (by the validator branch); where a transformation changed the function (not `--opt`), composed with it (#1112, `FV/E2E/PassTypedCleanup.lean`): `backend_correct_pass_{final_cleanupT,world_cleanupTC,world_cleanupTCF} (T := Opt.ConstPhi.run)` (constant-phi removal), `backend_correct_legal_wide_…` (`i128` legalisation), `backend_correct_legal_pass_wide_…` (both); without dead cleanup only constant-phi removal in the float scope, `backend_correct_pass_finalTCF` | `InSubsetT*`; `lowerFunction`, the typed validator `lowerCheckFor`, `prepare`, `checkAlloc`, `lowerRFunc` and the emission re-run and reproducing the emitted code; `formsCoveredB`; `Opt.Legal.checkW`; `Opt.ConstPhi.keeps` |

  On the Stock path the theorem's lowering premise `SemanticABI.checkCalls` is decided by the
  route's own validator while compiling (`SemanticNI.check`, `SemanticABI.checkCalls` or
  `lowerCheck`, each of which implies it), and the link from that run to the reported function is
  proved (#1101): `Backend.compileFileReturnPinWhen_checkCalls` (`FV/Backend/StockCheckCalls.lean`)
  states that a run of the file driver that reports a function of subset E compiled, neither
  unverified nor unvalidated, ran one of its 23 route lowerings with verification on for it, and
  that the code the allocator received is the stage `stageF` of a lowering `SemanticABI.checkCalls`
  accepts. A `Stock.D0`-eligible function on the legacy path is also named under the Stock theorem
  (the same theorem covers the disabled driver), composed as on the Stock path without `--opt`.

  **About the source function, or about the compiled function** (`about`). "About the source
  function": the theorem's CLIF function is the one in the CLIF file `cargo fv` handed to
  `lean-backend` (cg_clif's dump, decoded), the transformations that changed it composed in.
  "About the compiled function, after the `i128` legalisation / constant-phi removal / the
  mid-end (not composed on this path)": the theorem is about the function those transformations
  produced, because no per-function theorem composes them with the path (constant-phi removal of
  a function whose source is outside the scope: on the Stock path, not `Backend.verifiable`;
  unproven `--opt` rules; the mid-end with the Stock theorem; the typed scope).
  Its relation to cg_clif's function is then the passes' program-level refinement, which the
  executable-level theorems of `lean-link` state where they exist (*The executable compiler*,
  the `_sourceCp` theorems). A function compiled from cg_clif's optimised dump (the `.opt.clif`
  retry) says so. `by_theorem` counts these under their own key, `<theorem> (about the compiled
  function)`.

  **Hypotheses no tool decides** (premises of every theorem above, about the run and the code
  outside the function; docs/contracts/e2e.md, "Final hypotheses" and "The per-function
  verdict"): the callee contracts (`CalleeOk` of every call, `CalleeTryOk` at `try_call` sites:
  a callee behaves as its CLIF, whether Lean-compiled, cg_clif-compiled or in std), the external
  and indirect-call contracts (`XCallsOk`, `XCallsIndOk`), the TLS resolver (`TlsOk`), the
  linked symbol addresses (`X.sym` = the linker's), the ABI entry and stack room (`ActEntry`:
  `AbiCall`, `StackAvail`, `BodyEntryW`), the CLIF entry state and its relation to the machine
  (`ClifEntry`, `RelW`, `ArgsAtEntry`), and `TrapsExplicit` (the CLIF run traps only at
  explicit trap instructions).
* **verified (normal returns; unwinding trusted)** = verified as above for a function with
  `try_call`s whose unwinding is not covered: the theorem covers the runs in which every callee
  of a `try_call` returns normally (with the callee contract `CalleeTryOk` for its results); the
  unwinding path (landing pads, LSDA, unwind tables) is trusted. A `try_call` function whose
  compiled objects pass the unwinding theorem's checks (`unwCheck`, `savedCheck`,
  `padsNonzeroB`; S10e) is reported **verified**: `E2E.backend_correct_final_cleanup_unwind_any`
  covers its exceptional edges too (a caught exception reaches the handler with the payload, an
  uncaught one returns to the caller with the exception object and the caller's frame as the
  ABI requires), with the Itanium unwinder/personality model and the decoding of the emitted
  tables trusted. `lean-backend` prints `compiled, verified by <theorem> (about …; decided: …);
  unwinding by <unwinding theorem> (…)` for it, and for a function failing a check `compiled,
  verified for normal returns by <theorem> (…); try_call: unwinding, landing pads and the LSDA
  trusted (unwinding check failed: <check>)`. An
  `i128`-legalised `try_call` function is covered by `E2E.backend_correct_legal_unwind_any`
  (S10f) when, in addition, the handler-edge check `Opt.Legal.exnOk` accepts its legalisation.
  (The `_any` theorems drop the former check `lastCallsOk` on the calls of the last block,
  #622; the theorems without the suffix keep it as a premise.)
* **Non-vacuity.** Every top-level theorem has a witness that its contract premises can all
  hold for realistic callees (docs/contracts/e2e.md, "Non-vacuity";
  `E2E.backend_correct_final_witness`, `E2E.backend_correct_final_id`, and for functions with
  `try_call`s `E2E.backend_correct_final_try_witness`).
* **Validation budget.** "verified" needs the lowering validator (`lowerCheck`, whose
  acceptance the theorem assumes) to accept the function. Its time grows, in the worst case,
  with the number of blocks times the number of values (its dataflow computes every block's
  entry values; when the sparse computation does not settle, #1090, the dense fallback keeps a
  blocks × values table of bytes); the rest of it is near-linear in the instructions, and its
  memory is near-linear since #1057 (it re-runs the lowering recording the states without their
  vreg class arrays, `lowerCheck_eq_lite`, and earlier kept one copy of that array per
  statement: 13 GB on sha2's sha512 round function). The largest function measured,
  ark-ff's `MontConfig::into_bigint::<FqConfig, 4>` in ark-bn254 0.6.0's debug build (13,034
  blocks, 67,037 statements, 52,420 values: 683 M blocks × values), validates in 38 s; the
  skip of unused instructions after it (`skipDead`) takes 46 s and the whole `lean-backend`
  run 4 min 50 s, at 0.29 GB. As a guard against pathological inputs, `lean-backend` does not
  run it on a function with more than 1000000000 blocks × values (`Backend.validationBudget`;
  the measure was instructions × values before, which kept that function and two more of
  ark-bn254 out at 4.2 × 10⁹): such a function is
  compiled and reported **compiled, unverified** with the reason
  `validation budget: N blocks × values > 1000000000, lowerCheck not run`
  (`lean-backend` prints `compiled, unverified (validation budget): …`). The `i128`
  legalisation's validator (`Opt.Legal.checkW`) has a budget of the same size on the legalised
  function, measured in instructions × values (`Opt.Legalize128.overCheckBudget?`): over it,
  the function is reported unverified with
  `i128 legalized (outside backend_correct: validation budget: N instructions × values >
  1000000000, Opt.Legal.checkW not run)`. No function of std or `examples/` reaches either;
  ruint's macro-generated `bits::tests::test_primitive_shifts` reached the lowering budget's old
  measure (105,241 instructions, 7.4 × 10⁹) and is not measured under the new one.
  Both verdicts are known before the function is compiled, and in plain mode and under
  `--lean-link` (which keep cg_clif's code for every unverified function) `cargo fv` passes
  `--skip-unverified`: `lean-backend` does not compile such a function (`not compiled
  (--skip-unverified), unverified (…)`), and the report gives it the same fallback and reason
  as a compiled one.
* **Compile budget.** A function with more than 20000000000 instructions × blocks is not
  compiled (`unsupported: compile budget: N instructions × blocks > 20000000000`; cg_clif's
  code): a deterministic bound on the steps whose time grows faster than the function (the
  emission check's branch queries, `MachBuffer`'s erasures, branch relaxation; #1074). The
  largest function measured, ruint's `bits::tests::test_primitive_shifts` (2.2 × 10⁹), compiles
  in about 18 min; crypto-bigint's largest test function (10,201 instructions, 2.6 × 10⁷) in
  34 s.
* Not verified (trusted): rustc and cg_clif with its patch (Rust → CLIF and the dumps'
  external-name tables, docs/contracts/frontend.md), `clif-data-export` (the object's data
  objects), the object surgery above and the linker (both checked, for the
  program's code, data objects and symbols, by the binary check), std (the prebuilt standard
  library: std/core/alloc, compiler_builtins, musl libc; LLVM code; with `--build-std` only
  compiler_builtins and musl libc), dependencies excluded by
  `--members-only`/skip-deps (cg_clif code), and everything the report lists as unverified
  or fallback (cg_clif code). `--opt` runs unproven rules. Build scripts and proc macros
  (e.g. `serde_derive`) run on the host at build time and are plain rustc: they are not part
  of the target program, but the code they generate is, and it is compiled like any other
  code of the crate that uses it. The executable's `exe` line counts the prebuilt functions.
* The report is per function and per build. For the executable as a whole see below:
  *The executable compiler* (`--lean-link`: the guarantee is the general theorem
  `Link.DeadCleanup.compileExe_correct` and its variants, no per-executable proof) and the binary check; *Proving a crate*
  gives an optional, independent Lean-checked certificate.

### Optimised builds (`--release`, or a profile raising `opt-level`)

`cargo fv` passes the profile to cargo unchanged. cg_clif sets one Cranelift flag from rustc's
optimisation level: `opt_level=none` for `-Copt-level=0` (the default `dev` and `test`
profiles) and `opt_level=speed_and_size` for every other level (`--release`, `--profile bench`,
and any profile or per-package override with `opt-level` above 0). At `speed_and_size`
Cranelift runs its mid-end (`egraph_pass`: alias analysis with redundant-load elimination and
store-to-load forwarding, GVN, the ISLE `simplify` rules, elaboration) before lowering, and
cg_clif's object code, stock's, is compiled from that optimised function (cg_clif dumps it as
`<symbol>.opt.clif`).

`cargo fv` compiles every function from `<symbol>.unopt.clif`, cg_clif's output before
Cranelift's mid-end (rustc's own MIR optimisations of the profile are in it), in every
profile. So in an optimised build:

* the per-function theorems (`about the source function`), `lean-link`'s executable theorems
  (the bundle's program) and the binary check are about that unoptimised function; Cranelift's
  mid-end is neither applied to the verified code nor trusted. The exception is a function
  retried from its `.opt.clif` (step 4 of *How it works*): its `about` ends in `compiled from
  cg_clif's optimised dump (.opt.clif)`, and its theorem is about Cranelift's optimised function;
* fallback functions, the unverified ones (plain mode and `--lean-link`) and those `lean-link
  --verified` leaves out of a region keep cg_clif's code from the same build, i.e. stock
  Cranelift's optimised code;
* the Lean-compiled code is in general not byte-equal to stock's (stock compiles another
  function, the optimised one), and larger in total (measured below).

`cargo fv` reads `opt_level` from each function's dump header, not from `--release`, so profile
overrides count too. The report counts the Lean-compiled functions compiled from the
`.unopt.clif` while it is not `none` (`unopt_input_optimised` in `counts`, and
`unopt_input_opt_level` on each such function), and when there is at least one, cargo fv
prints after its `verified functions by theorem` line (M = verified + unverified):

```
cargo fv: N of the M Lean-compiled functions were compiled from cg_clif's unoptimised CLIF (.unopt.clif) while cg_clif optimised them (opt_level=speed_and_size in their dumps' header): a verified one's theorem is about the unoptimised function, Cranelift's mid-end is neither applied to it nor trusted, and stock compiles Cranelift's optimised function, so the code is in general not byte-equal to stock's (docs/USAGE.md "Optimised builds", #1119)
```

Measured (#1119, 2026-11-19, main faec4deba): `cargo fv test --release --lean-link --verified`
on 9 crates (blake2, crypto-bigint, itoa, memchr, num-traits, ryu, semver, serde_json, sha3)
verified 121,750 of 121,869 functions, the binary check passed on all 48 executables, and the
test outcomes were the same as stock cg_clif's `--release` on all 9 (1,423 outcomes). 23.1 % of
the verified functions (28,083 of 121,750) were byte-identical to stock cg_clif's, against
93.3 % (94,262 of 101,057) in the plain debug builds of the 7 of them whose debug profile is
unoptimised. The compared functions' code was 5.5–11 % larger than stock's (1.055–1.110×), and
the test suites took 1.02–1.21× stock's CPU time under qemu. No function was retried from its
`.opt.clif` in these builds.

A crate that raises `opt-level` in the profile a plain `cargo fv test` uses (as the workspace
root: a dependency's own `[profile]` is ignored by cargo) is in the same situation without
`--release`: memchr and base64 (`[profile.test] opt-level = 3`) and crypto-bigint
(`[profile.dev] opt-level = 2`) had 23.4 %, 24.4 % and 21.7 % byte parity in the crate
survey's debug builds (#1076), the other 27 crates measured 88.4–96.4 %.

Compiling Cranelift's optimised function instead (80.2 % byte-identical in the same release
builds) would make the theorems about it and put Cranelift's mid-end into the trusted base; the
options are in #1119. By default (the mid-end validator, below) `cargo fv` compiles it where a
proved validator accepts it, with the theorem still about the unoptimised function; the rest of
this section describes the functions it does not accept and `--no-midval` builds.

#### The mid-end validator: Cranelift's optimised function, theorem about the unoptimised one (#1119)

On by default in `cargo fv <build|run|test>` (plain mode, and `--lean-link --verified`;
`--no-midval` turns it off, separate target dir `…-nomidval`; `--midval` asks for it and is
refused with `--opt`, `--opt-proven-only` or `--lean-link` without `--verified`): for every
function whose dump header says cg_clif optimised it (`opt_level` not
`none`), `cargo fv` passes the function's `.opt.clif` to `lean-backend --midval-opt`.
`lean-backend` runs the mid-end validator's certificate generator `Opt.MidVal.emitC` on the
unoptimised function after constant-phi removal (`f`) and Cranelift's optimised function `g`,
and decides `Opt.MidVal.checkCertC f g cert hints` itself (the re-check with branch-condition
hints; nothing Cranelift or `cargo fv` says is trusted; `Opt.MidVal.check_soundC`: a run of `f`
that returns or traps is a run of `g` with the same results, memory or trap,
docs/contracts/midval.md). When it holds, `g` is compiled in place
of `f`, and a verified function's theorem is `E2E.backend_correct_midval_*`
(`FV/E2E/MidValPass.lean`, `MidValPassLegacy.lean`): the compiled code refines the
**unoptimised** function (its `about` is `the source function (.unopt.clif), compiled from
cg_clif's optimised dump validated by Opt.MidVal`). Otherwise (`rejected`, or `not composed`
when no theorem through the validator covers `g`'s compilation, e.g. a `try_call` without an
unwinding theorem for `g`) the function is compiled from its `.unopt.clif` exactly as without
the validator: the same object bytes and the same verdict. A function cg_clif did not optimise, and
every function of a build whose `opt_level` is `none` (the default debug profiles), is compiled
as with `--no-midval`. `fv-report.json` gives each such function `midval: {outcome, reason,
opt_level}` and `counts.midval_validated`; `cargo fv report` lists the outcomes by reason. The
outcome `validated-link` (counter `counts.midval_validated_link`) is a function `checkCertC`
rejects but the validator's hoisting mode accepts (`lean-backend` line `midval: validated at link
level (…)`; Cranelift hoisted a `symbol_value`, `tls_value` or `func_addr` out of a loop): it is
compiled from the optimised dump too and bundled with its `src_dump`, but its per-function
theorem is `g`'s own, about the optimised function (the report marks it `about the compiled
function`); only `link-check`'s `…_midS` and `lean-link`'s `…MidS` theorems, where named, are
about the unoptimised function, at the executable's symbol table (below).

**Executables** (#1119 layer 2): the binary check stays. `cargo fv` writes, for a function
compiled from its optimised dump, its `.unopt.clif` as `src_dump` into the bundle; `link-check`
re-decides every pair itself (`Link.midPairB`: `emitC`/`checkCertC` on the bundle's two texts) as
one more per-function check, so a failing pair fails that function, `--prune` drops it and its
callers, and the executable is not verified (#1131); when every pair holds it names the theorem
through the validator (`…_mid`, about the program of the unoptimised dumps). With `--lean-link
--verified`, `lean-link` decides the same pairs, leaves a failing one out of the region, and names
the `…_sourceMid` / `…TBMid` source theorems (docs/contracts/e2e.md, "Executables through the
mid-end validator"). `lean-backend --midval-opt` also requires `Link.midPairB` on the pair as
`link-check` takes it (after the `i128` legalisation) and `g`'s printed CLIF to parse back to `g`.
Before #1119 step 3 it was opt-in (`--midval`).

Measured (#1119, 2026-11-20, clifv-remote; tools of #1144's head 41bb21b3e = main a8845ea89's
validator, `checkCertC` with the default normaliser `Norm.stdT`): `cargo fv test --release`
with `--midval` and without (`--no-binary-check`) on the 9 release crates above:

| crate | verified (without → with) | validated | byte-identical to stock (without → with) | tests vs stock `--release` |
|---|---|---|---|---|
| blake2 0.11.0 | 1,298 → 1,298 | 858 (66.1 %) | 367 → 836 (28.3 % → 64.4 %) | SAME 12 / SAME 12 |
| crypto-bigint 0.7.11 | 43,170 → 43,170 | 36,354 (84.2 %) | 9,781 → 31,687 (22.7 % → 73.4 %) | SAME 657 / SAME 657 |
| itoa 1.0.19 | 15,874 → 15,874 | 13,341 (84.0 %) | 3,669 → 11,258 (23.1 % → 70.9 %) | SAME 13 / SAME 13 |
| memchr 2.8.3 | 5,051 → 5,051 | 4,383 (86.8 %) | 1,209 → 3,674 (23.9 % → 72.7 %) | SAME 136 / SAME 136 |
| num-traits 0.2.19 | 1,701 → 1,701 | 1,532 (90.1 %) | 389 → 1,341 (22.9 % → 78.8 %) | SAME 246 / SAME 246 |
| ryu 1.0.23 | 17,232 → 17,232 | 14,545 (84.4 %) | 4,126 → 12,357 (23.9 % → 71.7 %) | SAME 51 / SAME 51 |
| semver 1.0.28 | 16,397 → 16,397 | 13,804 (84.2 %) | 3,818 → 11,683 (23.3 % → 71.3 %) | SAME 38 / SAME 38 |
| serde_json 1.0.154 | 19,479 → 19,479 | 16,674 (85.6 %) | 4,329 → 12,596 (22.2 % → 64.7 %) | SAME 251 / SAME 251 |
| sha3 0.12.0 | 1,565 → 1,565 | 1,112 (71.1 %) | 396 → 1,084 (25.3 % → 69.3 %) | SAME 19 / SAME 19 |
| **total** | 121,767 → 121,767 | 102,603 (84.3 %) | 28,084 → 86,516 (23.1 % → 71.1 %) | |

Every one of the 19,164 functions not validated (rejected 18,196: `rewrite:operand` 8,637,
`rewrite:blocks` 4,809, `rewrite:domtree` 1,727, `shape:params` 1,002, `placement:symbol_value`
979, `rewrite:skeleton` 907, `rewrite:term` 97, `alias:store` 19, `placement:func_addr` 19; not
composed 968: `try_call` without an unwinding theorem for `g` 926, typed scope after the `i128`
legalisation or constant-phi removal of `g` 42) had the same object bytes and verdict as without
the flag. Without the flag, `lean-backend` of this branch and of main a8845ea89 gave identical
objects and messages on every input (the 9 crates' 121,862 and the debug builds of fv-demo,
survey and deps: 1,378, 3,251, 21,028), and `--midval` changed no byte and no verdict in those
debug builds (`opt_level` `none`).

With the binary check (#1119 layer 2, 2026-11-20, layer-2 tools on main a8845ea89's validator):
`cargo fv test --release --lean-link --verified` with `--midval` and without, on the same 9
crates: binary check 48 of 48 executables both ways (per crate equal), verified functions
121,767 both ways, functions left out of a region 2 → 1, test outcomes the same as stock's on all
9 both ways; 102,433 functions validated (84.1 %; layer 2's `lean-backend` also requires
`Link.midPairB` after the `i128` legalisation and the parse-back of `g`); byte-identical to stock
28,084 → 86,490 of 121,767 (23.1 % → 71.0 %). Plain `--midval` with the binary check: 28 of 28
executables of 7 crates; on serde_json and crypto-bigint the plain-mode binary check did not end
within 4 hours with `--midval`, and without it `link-check` stalls at the same step (#1145:
its GOT check on large release executables; `--lean-link --verified` is not affected).

Default on (#1119 step 3, measured 2026-11-20/21 on clifv-remote, layer-2 tools on main
62ec128f5's tree, the 9 crates with `--release`, validator on vs off): with `--lean-link
--verified` no executable, verified function or test outcome is worse on any crate (binary check
48 of 48 both ways, 121,767 verified, left out 2 → 1); summed tool wall time `lean-backend`
10,924 → 10,415 s, `link-check` 683 → 838 s, `lean-link` 941 → 965 s, `cargo fv test` 2,638 →
2,732 s (+3.6 %). Plain mode on the 7 crates whose plain binary check ends (#1145): 28 of 28
both ways, tests the same, `cargo fv test` 2,776 → 2,767 s. Debug builds (`opt_level=none`):
fv-demo, survey, deps and fv-demo with `--build-std` gave byte-identical objects and executables
and the same verdicts with the default on and with main's `cargo fv`.

Family 4 of the normaliser (neutral and affine constants, constants on the right, narrowed
`ireduce`; docs/contracts/midval.md; measured 2026-11-21 on clifv-remote, main 70b91376d's tools
against this one's, the 9 crates with `cargo fv test --release --lean-link --verified`, validator
on): binary check 48 of 48 both ways, 121,767 verified both ways, left out 1 → 1, test outcomes
the same as stock's on all 9 both ways; validated 102,433 → 107,461 (84.1 % → 88.3 %; up on every
crate); byte-identical to stock 86,490 → 89,929 of 121,767 (71.0 % → 73.9 %); `cargo fv test`
wall summed 2,986 → 2,790 s. Rejected `rewrite:operand` 8,637 → 3,168.

Constant-condition branch folding (`rewrite:blocks`; docs/contracts/midval.md; measured
2026-11-21 on clifv-remote, #1151's tools against this one's, the same 9 crates and command):
binary check 48 of 48 both ways, 121,767 verified both ways, left out 1 → 1, test outcomes the
same as stock's on all 9 both ways; validated 107,461 → 110,220 (88.3 % → 90.5 %; up on every
crate); byte-identical to stock 89,929 → 92,018 of 121,767 (73.9 % → 75.6 %); `cargo fv test` wall
summed 2,790 → 2,622 s. `lean-backend --midval-opt` compiles `g` only when link-check's `outFits`
check is no worse for it than for `f` (`outScopeLeB`): without that test, 41
crypto-bigint functions whose folded `g` no longer calls a stack-argument extern it still declares
left the executable's region (left out 1 → 42; #1152). Since #1152 the test is over the externs
`g` invokes (link-check's `okRWithTSRI`, #1086), so such a `g` is compiled. Measured 2026-11-30 on
clifv-remote, plain `cargo fv test --release`, main 9f5c052fb → #1152 at the same paths:
crypto-bigint 0.7.11 compiles 39 more functions from `g` (validated 41,810 → 41,849,
byte-identical to stock 35,544 → 35,583 of 43,194), k256 0.14.0 15 more (34,345 → 34,360; 28,675
→ 28,690 of 35,555), blake3 1.8.7 and serde_json 1.0.154 none; binary check 12/12, 2/2, 1/1, 8/8
both ways with every Lean-compiled function covered (none left out), tests the same as stock's
both ways; only the 54 recovered functions' bytes change, each to stock's.

Division by a constant (`skeleton-removed div`; docs/contracts/midval.md; measured 2026-11-21 on
clifv-remote, main with #1154's tools against this one's, the same 9 crates and command): binary
check 48 of 48 both ways, 121,767 verified both ways, left out 1 → 1, test outcomes the same as
stock's on all 9 both ways; validated 110,220 → 111,476 (90.5 % → 91.5 %; up on every crate);
byte-identical to stock 92,018 → 92,975 of 121,767 (75.6 % → 76.4 %); `cargo fv test` wall summed
2,678 → 2,664 s. The validator rewrites `f`'s `udiv`/`sdiv` by 1, `urem` by 1 and `udiv`/`urem`
by a power of two as Cranelift does; the magic-number divisions (394 of the 121,879 pairs) stayed
rejected until the magic-number paragraph below.

Removed block parameters and unsigned comparisons with 0 (docs/contracts/midval.md; measured
2026-11-22 on clifv-remote, main 8e750ac2f's tools against this one's, the same 9 crates and
command): binary check 48 of 48 both ways, 121,767 verified both ways, left out 1 → 1, test
outcomes the same as stock's on all 9 both ways; validated 111,476 → 113,187 (91.5 % → 93.0 %; up
on 8 crates, num-traits unchanged); byte-identical to stock 93,039 → 93,799 of 121,767 (76.4 % →
77.0 %); `cargo fv test` wall summed 5,014 → 4,542 s. The validator removes the block parameters
that `ConstPhi.run` keeps for the backend but Cranelift removes (functions with a `try_call`), and
folds the branches on `icmp ult x, 0`, `uge x, 0`, `ule 0, x` and `ugt 0, x`. The shared pair corpus
these validator measurements use is `~/clifv/shared/midval-corpus/` on clifv-remote (README there).

Removed block parameters in functions with a `call_indirect` (docs/contracts/midval.md; measured
2026-11-22 on clifv-remote, #1160's run against this one's tools, the same 9 crates and command):
binary check 48 of 48 both ways, 121,767 verified both ways, left out 1 → 1, test outcomes the
same as stock's on all 9 both ways; validated 113,187 → 114,001 (93.0 % → 93.6 %; up on 8 crates,
num-traits unchanged); byte-identical to stock 93,799 → 94,442 of 121,767 (77.0 % → 77.6 %). The
validator now removes those parameters also where `Opt.check` rejects the function because of a
`call_indirect` (its well-formedness check `wfCheck` reads the signature declarations). A
`symbol_value` that Cranelift hoists out of a loop stayed rejected (`placement:symbol_value`)
until the hoisting mode at link level below.

Swapped unit comparisons, parameters kept after the folds and family 5 (`x + (-y)`, `(-x) * k`,
`ireduce` of `ireduce`; docs/contracts/midval.md; measured 2026-11-25 on clifv-remote, main
7d58edddc's tools against this one's, the same 9 crates and command): binary check 48 of 48 both
ways, 121,767 verified both ways, left out 1 → 1, test outcomes the same as stock's on all 9 both
ways; validated 114,001 → 115,246 (93.6 % → 94.6 %; up on 7 crates, blake2 and num-traits
unchanged); byte-identical to stock 94,442 → 95,064 of 121,767 (77.6 % → 78.1 %); `cargo fv test`
wall summed 4,676 → 4,498 s. The validator now normalises `icmp ult 0, x` as the unit comparison
`condPrep` rebuilds on `g`, accepts Cranelift's code that keeps a block parameter left with one
incoming value only after a folded branch, and rewrites the three family-5 forms as Cranelift does.

The hoisting mode at link level (`symbol_value`, `tls_value` or `func_addr` hoisted out of a
loop: outcome `validated-link`; docs/contracts/midval.md; measured 2026-11-26 on clifv-remote,
main b525cc3db's tools against this one's, the same 9 crates, in plain mode and with `--lean-link
--verified`): binary check 48 of 48 both ways, 121,767 verified both ways, left out 0 → 0 (plain)
and 1 → 1, test outcomes the same as stock's on all 9 both ways; validated 115,246 → 116,352
(94.6 % → 95.6 %; 1,106 of them `validated-link`; up on 8 crates, num-traits unchanged);
byte-identical to stock 95,064 → 95,137 of 121,767 (78.1 % both); `cargo fv test` wall summed
3,541 → 3,517 s (plain) and 4,065 → 4,118 s. Of the 48 executables, link-check names a `…_midS`
theorem for 29 (plain) and 35 (`--lean-link --verified`); lean-link names `…MidS` source theorems
for 29, `…Mid` for 13 and none for 6 (as before); no executable lost its theorem about the
unoptimised dumps.

Division by a constant with magic numbers (`skeleton-removed div`; docs/contracts/midval.md): the
validator rewrites `f`'s `udiv`/`urem`/`sdiv`/`srem` by a constant other than 0, 1 and the powers
of two, at width 32 or 64, into Cranelift's multiply-high sequence (0.136.1's; 0.135.0, which the
pinned nightly's cg_clif links, has the same rules and magic numbers). Pairs of the shared corpus
accepted: 118,210 → 118,813 of 121,879 (measured 2026-11-26 on clifv-remote, 0 lost). The same 9
crates and commands (main b63bf2f98's tools against this one's, plain mode and `--lean-link
--verified`): binary check 48 of 48 both ways, 121,767 verified both ways, left out 0 → 0 (plain)
and 1 → 1, test outcomes the same as stock's on all 9 both ways; validated 116,352 → 116,928
(95.6 % → 96.0 %; 1,106 → 1,108 of them `validated-link`; up on 6 crates); byte-identical to stock
95,137 → 95,499 of 121,767 (78.1 % → 78.4 %); `cargo fv test` wall summed 3,700 → 3,670 s (plain)
and 4,500 → 3,998 s (main's runs overlapped a full gate).

Family 6, shifts and bitwise constants (docs/contracts/midval.md): the validator's normaliser
now reads `x * 2^s` and `x + x` of a shift by a constant as one shift or mask (`(x >> k) << k` is
`x & (-1 << k)`, `(x << a) << b` is `x << (a + b)`), drops an extension or truncation of a shift
amount, reassociates the constants of `band`, `bor`, `bxor` and `imul` (`imul (ishl x k) c` too),
and drops a neutral constant the narrowing of `ireduce` leaves. Pairs of the shared corpus
accepted: 118,813 → 119,273 of 121,879 (measured 2026-11-26 on clifv-remote, 0 lost).
The same 9 crates and commands (main d2095b5c6's tools against this one's, plain mode and
`--lean-link --verified`): binary check 48 of 48 both ways, 121,767 verified both ways, left out
0 → 0 (plain) and 1 → 1, test outcomes the same as stock's on all 9 both ways; validated 116,928
→ 117,356 (96.0 % → 96.4 %; 1,108 → 1,110 of them `validated-link`; up on 8 crates, num-traits
unchanged); byte-identical to stock 95,499 → 95,871 of 121,767 (78.4 % → 78.7 %); `cargo fv test`
wall summed 3,670 → 3,759 s (plain) and 3,998 → 4,377 s (this one's plain runs overlapped its full
gate).

Family 7, operand-dropping rewrites (docs/contracts/midval.md): where no other rule applies, the
validator's normaliser now reads `(x + y) - x` as `y`, `(x - y) + y` as `x`, and `x * 0`, `x & 0`,
`x | -1` as the constant. Pairs of the shared corpus accepted: 119,273 → 119,833 of 121,879
(measured 2026-11-26 on clifv-remote, 0 lost). The same 9 crates and commands (main 6e0245fcb's
code against this one's, plain mode and `--lean-link --verified`): binary check 48 of 48 both
ways, 121,767 verified both ways, left out 0 → 0 (plain) and 1 → 1, test outcomes the same as
stock's on all 9 both ways; validated 117,356 → 117,866 (96.4 % → 96.8 %; 1,110 → 1,129 of them
`validated-link`; up on 7 crates); byte-identical to stock 95,871 → 96,120 of 121,767 (78.7 % →
78.9 %); `cargo fv test` wall summed 3,759 → 4,109 s (plain, overlapping this one's full gate)
and 4,377 → 4,419 s.

Family A, branch folds through store-to-load forwarding (docs/contracts/midval.md): where Cranelift
folds a branch whose condition became a constant once a stored value was forwarded to a later load
(mostly Rust locals stored to a stack slot and reloaded), the validator forwards the same loads in a
copy of the unoptimised function (`fwdPre`) before its fold prep. It uses the copy only when its
own checker accepts the copy against the function (`fwdOk`). `icmp x, x` now reads as its constant.
Pairs of the shared corpus accepted: 119,833 → 120,258 of 121,879 (measured 2026-11-27 on
clifv-remote, 0 lost). The same 9 crates and commands (main
ccd4c6847's code against this one's, plain mode and `--lean-link --verified`): binary check 48 of
48 both ways, 121,767 verified both ways, left out 0 → 0 (plain) and 1 → 1, test outcomes the same
as stock's on all 9 both ways; validated 117,866 → 118,236 (96.8 % → 97.1 %; 1,129 → 1,141 of them
`validated-link`; up on 8 crates); byte-identical to stock 96,120 → 96,402 of 121,767 (78.9 % →
79.2 %); `cargo fv test` wall summed 4,109 → 3,921 s (plain, both overlapping a full gate) and
4,419 → 4,252 s.

Family 8, comparisons with an offset, saturating differences, products of constants and
differences of sums (docs/contracts/midval.md): Cranelift's `(x + k1) == k2` as `x == k2 - k1`,
`(x - y) >u x` as `y >u x`, `(x + k) >u x` as `x <u -k`, `(x * c1) * c2` as `x * (c1 * c2)` and
`(x + z) - (y + z)` as `x - y` are now read the same way by the validator's normaliser. Pairs of
the shared corpus accepted: 120,258 → 120,867 of 121,879 (measured 2026-11-27 on clifv-remote, 0
lost). The same 9 crates and commands (main f2635bda8's code against this one's, plain mode and
`--lean-link --verified`): binary check 48 of 48 both ways, 121,767 verified both ways, left out
0 → 0 (plain) and 1 → 1, test outcomes the same as stock's on all 9 both ways; validated 118,236
→ 118,826 (97.1 % → 97.6 %; 1,141 → 1,153 of them `validated-link`; up on 8 crates); byte-identical
to stock 96,432 → 96,742 of 121,767 (79.2 % → 79.4 %); `cargo fv test` wall summed 2,201 → 2,187 s
(plain) and 2,531 → 2,563 s.

Family 9, masks, narrowed shifts, complements, extensions, comparisons of extensions and of
`<=>`, `select` as min/max and multiply-high (docs/contracts/midval.md): Cranelift's `(x & y) | ~y`
as `x | ~y`, `~(x - 1)` as `-x`, `ireduce ((uextend x) << k)` as `x << k`, `ireduce (-(ext x))`
as `-x`, extensions of extensions, `(uextend x) <s 0` as `0`, `(sextend x) == 0` as `x == 0`,
`((x > y) - (x < y)) == -1` as `x < y`, `select (x > y) x y` as `max x y` and the high half of a
double-width product as `umulhi`/`smulhi` are now read the same way by the validator's
normaliser. Pairs of the shared corpus accepted: 120,867 → 121,229 of 121,879 (measured
2026-11-27 on clifv-remote, 0 lost). The same 9 crates and commands (main 26c49c216's code against
this one's, plain mode and `--lean-link --verified`): binary check 48 of 48 both ways, 121,767
verified both ways, left out 0 → 0 (plain) and 1 → 1, test outcomes the same as stock's on all 9
both ways; validated 118,826 → 119,140 (97.6 % → 97.8 %; 1,153 → 1,272 of them `validated-link`;
up on 8 crates); byte-identical to stock 96,742 → 96,882 of 121,767 (79.4 % → 79.6 %); `cargo fv
test` wall summed 2,187 → 2,196 s (plain) and 2,563 → 2,549 s (both partly beside other builds).

Family 10, pairs of constants, doubled sums and zero offsets (docs/contracts/midval.md):
Cranelift's `(a & 1) & (b & 1)` as `(a & b) & 1` and `(x + k1) + (y + k2)` as `(x + y) + (k1 +
k2)` (for `+`, `*`, `&`, `|`, `^`), `(x + k) * 2` as `(x + x) + 2k`, `(y + k) - k` as `y` and
`symbol_value + 0` as the `symbol_value` are now read the same way by the validator's
normaliser. Pairs of the shared corpus accepted: 121,229 → 121,441 of 121,879 (measured
2026-11-27 on clifv-remote, 0 lost). The same 9 crates and commands (main bdf5e92b3's code against
this one's, plain mode and `--lean-link --verified`): binary check 48 of 48 both ways, 121,767
verified both ways, left out 0 → 0 (plain) and 1 → 1, test outcomes the same as stock's on all 9
both ways; validated 119,140 → 119,339 (97.8 % → 98.0 %; up on 7 crates); byte-identical to stock
96,882 → 97,008 of 121,767 (79.6 % → 79.7 %); `cargo fv test` wall summed 2,196 → 3,488 s
(plain) and 2,549 → 4,128 s (beside two full gates and another agent's crate runs).

### The executable compiler (`--lean-link`, L1)

With `--lean-link`, the Lean-compiled code of every executable is written by one of
`lake exe lean-link`'s executable compilers, tried in this order: the typed Stock route
`Link.SemanticCompilerWith.attemptT` (when the units hold Stock-lowered code and a typed
function; deps, std and the typed survey crates in the gate), `Link.DeadCleanup.compileExeT`,
the ABI-aware route `Link.ReturnPinCompilerWith.attempt` (fv-demo and the survey in the gate),
`Link.SemanticCompilerWith.compileWithRoutes`, `Link.TypedCompilerWith.attempt`, and the plain
executable compiler `Link.DeadCleanup.compileExe` (the input conditions `InScopeP`, then the Lean
linker `Link.DeadCleanup.leanLink`, whose pipeline removes dead pure machine instructions,
docs/contracts/dead-cleanup.md; `lean-link --no-dead-cleanup` runs the baseline
`Link.compileExe`). No gate executable is written by the plain compiler: its paragraph below
describes the route the others refine. `lean-link` prints the compiler it took (`written by
…`) and the theorems of that route (`coverage: …`); each route theorem is about the compiler that
ran, on exactly the input it compiled (the coverage per route: the module docstring of
`FVTest/Link/LeanLinkMain.lean`; audit #1096). Every theorem name `lean-link` prints comes from
one table, `FVTest/Link/Coverage.lean` (#1104: a `Claim` per printed claim, its names printed
only when the premises the route decided hold; `FVTest/Link/CoverageTest.lean` checks every name
is a theorem; `scripts/check-coverage-literals.py` rejects any other theorem-name literal in the
driver). When `lean-link` prints `written by Link.DeadCleanup.compileExe`, the
executable is covered by the theorems its `coverage:` line names (docs/contracts/e2e.md, "The
executable compiler" and "The shipped compiler"), proven once for every input:
`compileExe_correct` (whenever code outside the program calls one of its Lean-compiled
functions from which no call cycle is reachable, per AAPCS64 and its contract, the
executable's own instructions refine the whole-program CLIF run), `compileExe_correct_peak`
(any entry, recursive ones included, given `frameDrop + D·d` bytes of stack for a run of call
depth `d`) and, for an input in the source domain `SrcScopeB`, `compileExe_correct_sourceCp` and
`compileExe_correct_source_peakCp` (the same about the bundle's program before the `i128`
legalisation and constant-phi removal, the `i128` arguments and results split per the ABI; #1052:
the compiled input's own source program holds each constant-phi-removed function after the
legalisation, so the `_source` theorems at the compiled input would need `SrcScopeB` of a program
that is not the bundle's). Nothing is generated or
checked per executable for that guarantee: the facts about the compiled code are theorems, and
the facts about the bytes the linker wrote (headers, cg_clif's data objects, the symbol table,
the region's segment) are checks inside `leanLink`, so a failure is a link error, not a weaker
guarantee; on `lean-ld`'s output (the default) they are theorems (`Link.Ld.file0OkB_ld`, from
`Plan.specOkB`, which `lean-link --ld` decides and reports; it also decides on `lean-ld`'s inputs, without linking, the premises of `Link.DeadCleanup.compileExe_total_ldIn`, the compiler's totality on them, and prints `lean-ld's inputs meet the input conditions`). The remaining premises are the contracts of the code outside the program and that
the CLIF run traps only explicitly. When `lean-link` prints `written by
Link.DeadCleanup.leanLink` (`coverage: none`: the program fails an input condition, which it
names), the executable is linked the same way but not covered by `compileExe_correct`; the
binary check and `link-proof` below still apply. `cargo fv build --lean-link --verified`
refuses that case, inputs outside `SrcScopeB` and functions outside the input conditions decided
on the CLIF alone (`fnScopeInB`, naming the failing ones); when only some functions fail a
per-function condition (and the program-wide ones hold), it links the executable again with those
functions left out of the region (their cg_clif code stays, as a fallback's; std's indirect-call
sites, docs/plans/std.md §2.1): every executable it writes is covered by its route's theorems,
and its input meets `InScopeIn`, the input conditions on which `Link.DeadCleanup.compileExe` is
proven total (`Link.DeadCleanup.compileExe_total_reach_input`); a totality claim is made only when
that compiler (or `compileExeT`/`compileExeT3`) wrote it, as the Stock routes have no totality
theorem. When the executable linked again takes the
typed scope (its typed Stock route `attemptT_correct` has no per-function input premise, #754),
only the functions failing a condition of the source domain or of the admission, or a call-site
condition `callScopeB` (which that route checks again on the compiled code), are left out; those
failing only another program-level condition (`indB`, `declSigB`/`outScopeB` of the compiled
program: premises of the integer route) stay in (#1076). Such an executable is outside
`InScopeInT`: `lean-link`'s coverage line counts those functions and makes no totality claim
for it. The typed Stock route also accepts an input whose source program is only in
`SrcScopeTB` (#1076: an `i128` function with a `try_call_indirect` at an `i128`-free signature,
as Rust's `Box<dyn Any>::downcast`, meets `legalOkTB` but not `legalOkB`), covered by the
legalisation's refinement `legalProg_refinesT` (and `attemptT_correct_sourceTB` where the route's
input is in `SrcScopeTB`); on every other route those functions are left out.

With `--opt-proven-only`, `--lean-link` runs `lean-link --opt`: the optimising executable
compiler `Link.DeadCleanup.compileExeOpt` (the same compiler on the functions the Lean mid-end
`Opt.optimizeExe` optimised with the proven rules, as `lean-backend --opt-proven-only` compiled
the units; S1/S2), covered by `compileExeOpt_correct{,_peak}` and, in `SrcScopeB`,
`compileExeOpt_correct_source{,_peak}Cp` (relating the executable to the **unoptimised** bundle's program;
docs/contracts/e2e.md, "The optimising executable compiler"). `lean-link` prints `--opt:
optFallbacks: N of M`: the functions whose printed optimised CLIF did not parse back to it and
were compiled unoptimised (0 on fv-demo and the survey). On fv-demo and the survey the test
results and verified counts are those of the default, with 2–3% smaller regions (fv-demo
193628 → 189036 bytes, survey 564512 → 547428). The binary check below recompiles the
unoptimised CLIF, so it reports `not verified` under `--opt-proven-only` (with or without
`--lean-link`).

The binary check (below) and `cargo fv link-proof`/`crate-proofs/` (*Proving a crate*) stay
available as an **independent certificate**: they re-decide the checks on the linked file and
for the regalloc2 allocation as given, by compiled evaluation (`native_decide`). They are not
needed for the guarantee of `--lean-link` executables.

### The executable as a whole (binary check)

After the build, `cargo fv build`/`test`/`run` checks every linked executable with
Lean-compiled code against an executable-word theorem (docs/contracts/e2e.md, "Binary level
(M9)", "What `cargo fv`'s binary check establishes"): it runs `cargo fv link-proof` on the
executable (into `target/fv/<mode>/bin-check/<tag>/`) and `link-check --prune`, which decide the
checker of the program's results (`okB:`; `checker:` integer, i.e. the return-pin production
checks, or a typed one), the binary checks (the executable's code is the compiled code with
resolved relocations — `cargo fv` links with lld's `--no-relax` so the address pairs stay as
emitted —, its data objects and symbols are the program's), the code map (`codeMapB`), the GOT
slots (`GotOk`) and the stack bound, and name the theorem these instantiate (`theorem:`);
one verdict per executable:

```
cargo fv: binary …/values-5203fc787ef73bb4: verified: E2E.ReturnPinExecBytes.binary_correct_exec_proven holds for its 493 Lean-compiled functions; stack: 3008 bytes at most (no call cycle)
cargo fv: binary …/deps: verified: E2E.SemanticExecBytes.binary_correct_exec_provenTS (E2E.SemanticExecBytes.binary_correct_exec_peak_provenTS for the functions whose calls reach a call cycle: their stack stays a premise) holds for its 17243 Lean-compiled functions; stack: recursive: the calls of 1832 function(s) reach a call cycle (their stack stays a premise); the other 15411: 61968 bytes at most
cargo fv: binary check: 18 of 18 executable(s) verified (docs/contracts/e2e.md, "Binary level (M9)"); the theorems link-check names cover 3251 of their 3251 Lean-compiled function(s) (per executable: lean-link's region count with --lean-link, else its resolved Lean markers; a function in several executables counts in each)
```

or `not verified: …` with the failing check (`binary check failed: FAIL code=… — BIN …`, the
code map, the GOT check, or the first function failing the checker, the others still covered).
*Verified* means: whenever code outside the program calls one of these functions per AAPCS64
and its contract (`OutsideCall`: arguments, free stack of the printed size, its CLIF-visible
memory related to the machine's), in a machine state holding the executable's read-only bytes,
the executable's own words refine the whole-program CLIF run; the premises left are the
contracts of the code outside the program (std, musl, fallback functions) and that CLIF traps
only explicitly. The verdict is computed by `link-check` (compiled Lean); for a kernel-checked
certificate generate the proof with `cargo fv link-proof --lean` (below; its proof files state
the linked machine model's theorem, `backend_correct_program`, not the executable-word one).
`--no-binary-check` skips it (its cost grows with the number of Lean-compiled functions of each
executable: under a second per survey executable).

The program link-check checks holds every Lean-compiled function of the executable: with
`--lean-link` the functions of the codegen units whose code `lean-link` put in the region (also a
unit whose own object the link did not take: an archive member is extracted only for a non-weak
undefined reference to one of its symbols, so a member that only holds weak copies of region
functions can be left out, e.g. k256's `zerocopy` unit, #1130), else
those of the units whose object the link map names. An executable is verified only when the
theorem's instance covers all of them: the number of functions it covers (link-check's
`--prune` count) must equal lean-link's region count (with `--lean-link`) or the number of Lean
markers resolved in the executable; otherwise the line says `not verified: the binary check
covers N function(s), the executable has M Lean-compiled function(s) (…)`, and a Lean-compiled
function whose marker is in the link map but not in link-proof's bundle is named with its
codegen unit. `target/fv-report.json` records both counts per executable (`binary.bin_check`:
`functions`, `functions_from`, `checked`, `verified`, `summary`).

## Proving a crate (`cargo fv link-proof`, optional)

Optional: an independent, standalone certificate per crate. For executables linked with
`--lean-link` by `Link.compileExe` the guarantee is the general theorem
`Link.compileExe_correct` (*The executable compiler* above); no per-crate proof is needed.

`E2E.backend_correct_program` covers a whole program: the linked code of a set of functions,
each calling the others' compiled code, refines the program's CLIF run; only calls outside the
set go to a base environment whose contracts stay premises (std, other crates, the runtime).
For a crate built by `cargo fv`, its premise `LinkSys.Ok` can be checked and proven per crate
(docs/contracts/e2e.md, "Crate-level instance"):

```
$ cd examples/survey && cargo fv test -p g_u128 --keep-temps
$ cargo fv link-proof --exe /g_u128/ --exe /values- --crate g_u128 --prune \
    --lean ../../crate-proofs/Crates/GU128.lean --module GU128
cargo fv link-proof: 19 functions of 1 codegen unit(s) of …/values-b9a5804fcd4b2231 (skipped 0), 68 addresses (0 names unresolved) → …/target/fv/link-proof
link-check: …/values-b9a5804fcd4b2231
  static checks (the validators): 0 function(s) fail
  static checks done in 95 ms
  19 functions, 68 link-map addresses, 30 CLIF image symbols, D = 144; checked in 100 ms
  --prune: 19 of 19 functions pass (0 dropped)
  okB: true
  relocations: 6 bl, address pairs 0 nop+adr, 0 adrp+add, 68 adrp+ldr (GOT), 0 TLSDESC sequences
  binary checks done in 22 ms
  binary: ok (19 functions, 865 words, 38 data objects, 68 symbols)
  wrote ../../crate-proofs/Crates/GU128.lean
  19 functions, 19 entries
$ cd ../../crate-proofs && lake build Crates.GU128
```

1. Build with `cargo fv build` or `test` (the inputs are kept unless `--no-binary-check`;
   `--keep-temps` keeps the whole work directories).
2. `cargo fv link-proof` picks the executable whose path contains every `--exe` (default: the
   only one linked) and the Lean-compiled, **verified** functions of its codegen units (with
   `--lean-link` the region's units, the list `lean-link` placed, recorded as `cgus` in
   `target/fv/<mode>/tmp/link-<tag>.json`; else the units whose object the link map names;
   `--crate NAME`: only the crate's own units, `NAME-<hash>`; a Lean-compiled function of the
   executable left out of the bundle is named), and writes `--out` (default
   `target/fv/link-proof`): `bundle.json`, the frontend bundle (docs/contracts/frontend.md:
   per codegen unit the paths of the functions' CLIF files and allocator answers, of its
   data objects, its local symbols and the merge's names; the executable's symbols and the
   functions' Lean code addresses). It rewrites nothing: the renaming to linked symbols, the
   data objects the functions reach and the CLIF image's symbols are computed in Lean
   (`Front.assemble`, proven: `Front.buildSpec_spec`). It then runs `lake exe link-check` on it (build it once: `lake build link-check`),
   passing `--prune`, `--lean`, `--module`, `--entries`.
3. `lake exe link-check DIR` compiles every function again in Lean from its CLIF and allocation,
   evaluates the checker `E2E.LinkCheck.okB` and prints the failing premises of `LinkSys.Ok` per
   function, with details (the call site, the undeclared name), and a count per premise.
   `--prune` drops the failing functions and their callers (transitively), so the rest is
   closed under calls. Recursive calls retain their original names and enter the same
   function's code; no self-call alias is synthesized. Then the **binary checks**
   (`FV/E2E/BinCheck.lean`, e2e.md "Binary level (M9)") read the executable: every compiled word
   of the (pruned) program at its address, every relocation resolved (`bl` targets, address
   pairs as emitted with resolved immediates, GOT slots, TLSDESC in lld's local-exec form), the data objects the program reaches and
   the symbol table against the link map; `BIN …` lines say what differs, `binary: ok` /
   `binary: FAIL …` is the verdict. `--profile` times the slowest functions. Exit status 0
   iff the (pruned) set passes both.
4. With `--lean FILE --module NAME` (and the checks passing) it writes the proof: `okB_input`
   (`native_decide`: `globalB_input` for the program, `sliceK_ok` per slice of 32 functions),
   `link_ok` (`LinkSys.Ok` of the crate for every base environment satisfying `BaseOk`),
   `base_closed` (the base premises are satisfiable; written when no function has
   `tls_value`), `entries_present`, `correct_<i> : CrateStmt input "<symbol>"` for every
   function (`--entries a,b`: those), and `bin_ok (file) : Elf.Agrees file exAll → BinOk input
   dataObjs file` (the binary checks by `native_decide` on excerpts of the executable embedded
   in the files). Up to 32 functions it is one file; beyond, `FILE`
   imports `NAME/Input.lean` and one module per slice, `NAME/SliceK.lean` (rewritten on every
   run), which Lake builds in parallel. The proof does not trust `link-check`: `native_decide`
   evaluates `okB` and the binary checks again, and `okB_sound`, `binOk_of` are theorems.
5. Build it in the package `crate-proofs/` (`FILE` under `crate-proofs/Crates/`, `lake build`
   there, or `lake build Crates.NAME`): it loads the compiled code of `FV.E2E.LinkCheck`,
   `FV.E2E.StackBound`, `FV.E2E.BinCheck` and their imports as a shared library (`fvcheck`, built by Lake from the
   same sources), so `native_decide` runs the checker natively instead of in Lean's interpreter
   (about 15× faster).

What the theorem says, and assumes: e2e.md "Crate-level instance" (the base environment's
contracts, `BaseOk`, are premises; the entry state is a premise as in `backend_correct_program`).
What blocks functions today (blocker list there): nothing on the surveyed crates: every function
of the nine survey crates passes, and all 550 of `examples/fv-demo`'s (with its recursive
function's alias, 551 functions of the program; since agent/sret-purpose, `call_indirect`
requires the callee's parameter purposes to match, so its two `catch_unwind` shims no longer
reach the `sret` vtable methods). Times: under a second per survey crate and 5 s for `fv-demo`
in `link-check`; `lake build` of all ten proofs (`crate-proofs/Crates/`, `fv-demo`'s 551
functions in 18 slices) about 13 s.

**Regenerating the checked-in proofs.** The files of `crate-proofs/Crates/` written by
`link-proof` embed the compiler's output (the CLIF, the register allocator's answers, the
executable's bytes), so any change to generated code makes them fail. A PR that changes generated
code reruns `scripts/regen-crate-proofs.sh` (the survey's `cargo fv test --keep-temps`, `a_arith`
again with `--panic-abort`, `fv-demo`'s `cargo fv build --keep-temps`, then `link-proof --prune`
per crate into the existing files) in the same PR and commits the result, after building this
checkout's tools (`lake build lean-backend clif-decode link-check dead-cleanup-generate`; `cargo build --release -p
cargo-fv -p clif-data-export -p lean-regalloc` in `rust/`). `fv-demo` currently proves 557 of its
558 functions (`_RNxC7fv_demo12Hg2RhPxboVSE` fails `callRegs/blrRegs`, #709). The script also
writes `Crates/InScopeInputs/{AArith,FvDemo}.lean` (for `Crates.InScopeWitness`) from `a_arith`
and `fv-demo` built once more with `FV_PIPELINE_T=1` (`lean-backend --pipeline-t`: `pipeT`'s
pipeline, the D0 lowering without dead cleanup or Stock routes, the compiler
`crate_correct_inScope` covers; off by default) into `target/pipeline-t`, and `link-check
--input-only FILE --module NAME`, which writes the crate's `LinkInput` alone. Last, it rewrites the
closed cleanup fixtures `Crates/DeadCleanupGenerated{,Split}.lean` with `lake exe
dead-cleanup-generate` (FVTest/Link/DeadCleanupGenerate.lean: the `cleanup_unused` fixture, 1 and
33 copies, compiled by `Link.DeadCleanup.compileExe` and written by `leanFilesCleanup`, #745).
The script's output does not depend on the machine (#984): rustc gets `--remap-path-prefix` for the
checkout (`/clifv`) and for the toolchain's library sources (`/rustc/<commit>`), cargo then keeps
RUSTFLAGS (with the absolute path of cg_clif) out of the `-<16 hex>` in its file names, from which
cargo fv derives its `__fv_<12 hex>_` symbol prefixes, the builds go to target directories of their
own (`target/regen`, `target/pipeline-t`, removed first), and the generated files name the
executable by its path inside the repository. The generated modules are removed before they are
written, so a step that writes nothing shows as deleted files. The CI full gate's job `crate-proofs
freshness` (#994) reruns the script and fails on any difference from the committed files, so a PR
that changes generated code and does not regenerate is red even when the old proofs still build;
when it is red, rerun the script or apply the patch in its artifact.

## Examples and results

* `examples/fv-demo`: a library with 19 unit tests: integer arithmetic, slices, enums,
  Option/Result, iterators, u128/i128, `dyn` traits and closures, four `should_panic` tests,
  `sret_interop`, six unwinding tests and `thread_locals` (`thread_local!` with a const and a
  lazy initializer, one instance per thread, checked across a spawned thread). `sret_interop` calls between Lean and cg_clif code
  through the struct-return convention, in both directions; the cg_clif side is kept by
  `package.metadata.fv.skip`. The unwinding tests (module `unwind`) panic through Lean frames
  without landing pads: `catch_unwind` with the payload checked, `Drop` during unwinding with
  an observable log (two guards in a cg_clif frame with a landing pad, dropped in order), a
  nested catch + `resume_unwind` through further Lean frames, a `should_panic` through
  Lean → cg_clif → Lean, and callee-saved registers (x19–x28 saved by the Lean frames between
  the panic and the catch) that must hold their values after the catch. There is also a
  binary: `cargo fv run -- 97 84 36`.
* `examples/survey`: the nine crates of the Rust CLIF survey (`scripts/rust-clif/corpus/*.rs`,
  used in place) as a workspace. Each crate's `tests/values.rs` checks the values in
  `tests/expected.txt`, which `gen-expected.sh` computes with rustc's LLVM backend for the
  same target (under qemu). There are 53 tests, including 9 `should_panic` ones.
* `examples/deps`: a crate with real crates.io dependencies from the offline registry
  (`Cargo.lock` committed, `.cargo/config.toml` sets `net.offline`): serde + serde_derive
  (a proc macro, host-built), serde_json, regex, sha2, tiny-keccak, num-bigint, base64, hex,
  hashbrown, indexmap, smallvec, arrayvec, bitflags, byteorder, crc32fast, itoa, ryu, memchr,
  num-traits, rand — 42 dependency packages compiled for the target (and 6 host-only ones:
  serde_derive, proc-macro2, quote, syn, unicode-ident, autocfg). 16 tests check reference
  values (serde_json round trips of a derived struct, regex captures/replace/sets, SHA-2 and
  Keccak/SHA-3 test vectors, big-integer factorials, base64/hex round trips, hashbrown/indexmap
  operations, rand with fixed seeds against the LLVM build's values, …). See *Dependencies*.

Results (2026-09-30, agent/trycall-proof: `try_call` verified for normal returns, near-linear
lowering validator; `examples/compare.sh`, which requires every test outcome to match the
`cargo test` LLVM run; panic=unwind with the unwinding cg_clif, the default):

| | profile | tests | functions | verified | unverified | fallback | of which landing pad | Lean in exe |
|---|---|---|---|---|---|---|---|---|
| fv-demo | debug | 19/19 | 1346 | 1272 | 68 | 6 (skip) | 0 | 890 |
| fv-demo | release | 19/19 | 953 | 882 | 65 | 6 (skip) | 0 | 662 |
| survey | debug | 53/53 | 3179 | 3029 | 150 | 0 | 0 | 3179 |
| survey | release | 50/50 + 3 ignored (overflow checks off) | 2208 | 2091 | 117 | 0 | 0 | 2208 |
| vendor | debug | 187/187 + 2 ignored | 4399 | 4191 | 208 | 0 | 0 | 4273 |
| vendor | release | 187/187 + 2 ignored | 3082 | 2847 | 235 | 0 | 0 | 2872 |

After agent/indirect-proof (2026-10-01: `call_indirect`, `func_addr`, `try_call_indirect`
verified; debug, `examples/compare.sh` SAME for all three: fv-demo 19, survey 53, vendor 189
test outcomes): fv-demo 1320 verified of 1346 (20 unverified, 6 fallback), survey 3147 of 3179
(32 unverified), vendor 4302 of 4399 (97 unverified); of them `verified (normal returns;
unwinding trusted)`: 252, 493, 837. No function is unverified for an indirect call any more
(the remaining reasons: atomics/`bmask`/`fence`, `tls_value`, stack-passed parameters or call
arguments, calls of functions of the same file, rejected `i128` legalisations). Release
builds were not re-measured.

After agent/atomics-proof stage A (2026-10-01: `bmask`, `atomic_load`, `atomic_store` and
`fence` verified; `atomic_rmw`/`atomic_cas` not yet; debug, `examples/compare.sh` SAME for all
three): fv-demo 1323 verified of 1346, survey 3156 of 3179, vendor 4324 of 4399.

After agent/atomics-proof stage B (2026-10-02: `atomic_rmw`/`atomic_cas` verified; debug,
`examples/compare.sh` SAME for all three in debug and release): fv-demo 1332 verified of 1346
(8 unverified, 6 fallback), survey 3174 of 3179 (5 unverified), vendor 4381 of 4399
(18 unverified).

After agent/stack-tls-proof stack arguments (2026-10-01: stack-passed parameters and stack-passed
arguments of `call` verified; debug, `examples/compare.sh` SAME for all three): fv-demo 1332
verified of 1346 (8 unverified, 6 fallback), survey 3174 of 3179 (5 unverified), vendor 4395 of
4399 (4 unverified: 3 `tls_value`, 1 stack-passed arguments of a `try_call`).

After agent/stack-tls-proof `tls_value` (2026-10-01: `tls_value` verified, one thread, the
TLSDESC hook contract `TlsOk`; debug, `examples/compare.sh` SAME for all three: fv-demo 19,
survey 53, vendor 189 test outcomes): fv-demo 1336 verified of 1346 (4 unverified, 6
fallback), survey 3174 of 3179 (5 unverified), vendor 4398 of 4399 (1 unverified: stack-passed
arguments of a `try_call`). `lean-e2e-check`: 1148 in scope (1146 before, plus the 2 functions
of `corpus/clif-regress/tls_elf_gd.clif`), 0 rejected, 0 not covered.

After agent/last-unverified (2026-10-01: stack-passed arguments of a `try_call`, `try_call` and
`call_indirect` in `i128`-legalised functions, recursion through the self-call alias;
debug, `cargo fv build --tests`): fv-demo 1340 verified of 1346 (0 unverified, 6 fallback:
`package.metadata.fv.skip`), survey 3179 of 3179, vendor all verified. The last unverified
functions were: the 5 survey `g_u128` test functions (`try_call`s of `i128` functions) and 2
fv-demo `downcast_ref` instances (`call_indirect`), rejected by `Opt.Legal.check`; vendor's
`hashbrown` `reserve_rehash` (a `try_call` of an extern with more than 8 parameters); and
fv-demo's recursive `unwind::deep` (2 instances: a call of a function of the file).
`examples/compare.sh` SAME for all three, debug (fv-demo 19, survey 53, vendor 189 test
outcomes; `cargo fv test`: fv-demo 1340/1346, survey 3179/3179, vendor 4399/4399) and
`--release` (fv-demo 947/953, 6 fallback; survey 2208/2208 — the last 5, release `g_u128`
test functions passing function pointers (`func_addr`) to the harness, are verified since
`Opt.Legal.check` plans `func_addr`; vendor 3082/3082).

Of the verified, `verified (normal returns; unwinding trusted)`: fv-demo 231 / 204, survey
492 / 419, vendor 820 / 727 (debug / release). Before (main fbbd5d9, `try_call` functions
compiled but unverified) survey debug had 2537 verified of 3179. No function is over the
validation budget. `cargo fv test` wall time (a full rebuild of the workspace members, then
the tests under qemu): fv-demo 4 s / 3 s, survey 9 s / 7 s, vendor 16–20 s / 12–14 s (two
runs); plain cg_clif
`cargo test` in a fresh target directory: 0.3 s / 0.3 s, 0.9 s / 1.1 s, 3.6 s / 2.5 s. (Before
the near-linear validator, `lean-backend` ran for over an hour on each of the survey's largest
`try_call` test functions, and the survey build did not finish.)

After agent/trycall-contract (2026-10-02: `CalleeTryOk` satisfiable, the `try_call` payload
defs dead on the normal return; debug, `cargo fv test`): fv-demo 1340 verified of 1346 (6
fallback), survey 3179 of 3179, vendor 4527 of 4527, deps 20821 verified of 21021 (20824
compiled); of them `verified (normal returns; unwinding trusted)`: fv-demo 253, survey 498,
vendor 886, deps 3144. Between agent/callee-fix and agent/trycall-contract, with the `try_call`
functions reported unverified: fv-demo 1087, survey 2681, vendor 3641, deps 17677 verified.
`examples/compare.sh` SAME for all three (fv-demo 19, survey 53, vendor 189 test outcomes).

After S10e (#232, the unwinding theorem, lean-backend's unwinding checks; debug, panic=unwind,
`cargo fv test --no-run`): fv-demo 1346 verified of 1352 (6 fallback: skip), survey 3179 of
3179. Of them `verified (normal returns; unwinding trusted)`: fv-demo 254 → 0, survey 498 → 5
(the `try_call` functions inside `E2E.backend_correct_final_cleanup_unwind` are now plain
verified). The 5 left are survey's `i128`-legalised g_u128 `values` test functions (`arith#1`,
`bytes_bits#1`, `compare#1`, `division#1`, `shifts#1`): no unwinding theorem composes the
`i128` legalisation yet. No function failed an unwinding check.

After S10f's `i128` unwinding theorem (#233, `E2E.backend_correct_legal_unwind`, lean-backend
runs `Opt.Legal.exnOk`; debug, panic=unwind, `cargo fv test --no-run`): survey 3179 of 3179
verified, `verified (normal returns; unwinding trusted)` 5 → 0.

After S10f's mid-end unwinding theorem (#233, `E2E.backend_correct_opt_exe_cleanup_unwind`;
lean-backend recomputes `Opt.optimizeExe` of the source function; debug, panic=unwind,
`cargo fv test --no-run --opt-proven-only`): fv-demo 1346 verified of 1352 (6 fallback: skip),
`verified (normal returns; unwinding trusted)` 246 → 0; survey 3179 of 3179 verified, 456 → 0
(the 5 `i128`-legalised `g_u128` `values` functions by `E2E.backend_correct_legal_opt_unwind`).

With `--lean-link` (S10f), `lake exe lean-link` also checks the executable's unwind tables
(`Link.DeadCleanup.unwOkB`: libunwind's `.eh_frame_hdr` search finds, for every Lean-compiled
function, an FDE and LSDA decoding to the theorem's tables; the per-function unwinding checks)
and then adds `exceptional edges: Link.DeadCleanup.compileExe_correct_unwind,
Link.DeadCleanup.compileExe_correct_unwind_peak` to the `coverage:` line (otherwise it prints
`exceptional edges not covered (unwOkB: …)` and writes the file as before). With
`--opt-proven-only`, `lean-link --opt` decides `Link.DeadCleanup.compileExeOptU` (`unwOkB` of the
optimised input) and adds `exceptional edges: Link.DeadCleanup.compileExeOpt_correct_unwind,
Link.DeadCleanup.compileExeOpt_correct_unwind_peak` (S10g, #404). fv-demo's two executables
pass it, linked by `lean-ld` (the default), with and without `--opt-proven-only` (2026-10-22:
`cargo fv test --lean-link [--opt-proven-only]`, 21/21 tests); it adds roughly 0.3–2 s per
executable (it recomputes the pipeline's results).

With the shipped cg_clif (no landing pads; before the external-name tables, #221, `cargo fv`
could still use it) or `--panic-abort` there are no landing-pad fallbacks:

| | configuration | tests | functions | verified | unverified | fallback | Lean in exe |
|---|---|---|---|---|---|---|---|
| fv-demo | debug, shipped cg_clif, unwind | 14/18, the same 4 fail under plain cg_clif | 1111 | 804 | 298 | 9 | 733 |
| fv-demo | release, shipped cg_clif, unwind | 14/18, likewise | 746 | 509 | 204 | 33 | 503 |
| fv-demo | debug, `--panic-abort` | 14/18, likewise (the 4 need unwinding) | 1104 | 799 | 296 | 9 | 731 |
| survey | debug, shipped cg_clif, unwind | 53/53 (= LLVM) | 3179 | 2224 | 928 | 27 | 3152 |

The tables count each unit separately: a library compiled as an rlib and as its unit-test
harness appears twice. Since landing pads are Lean code (agent/fv-trycall) there are no
landing-pad fallbacks; before, they were the price of panic=unwind with landing pads
(functions with a `Drop` value live across a call, closures run by `catch_unwind`, …), and
`--panic-abort` avoided them. In the survey, with `--panic-abort` or the shipped cg_clif,
every function of the nine survey libraries runs Lean code (`cargo fv build --workspace --lib
--no-fallback --panic-abort` passes). Unverified: landing pads, indirect calls and
atomics (`sret` functions are verified since agent/sret-proof: survey debug, panic=unwind,
`cargo fv test --no-run`: 1965 → 2537 verified of 3179, the 652 "sret parameter" functions
now verified or, 80 of them, reported for their indirect calls; 53/53 tests pass). Before panic=unwind (panic=abort,
13 fv-demo tests), `--opt-proven-only` (survey 53/53), `--opt` (fv-demo 13/13) and
`--trap-replaced` (fv-demo 13/13) gave the same test outcomes.

Before agent/fv-deps, a crate with crates.io dependencies (`itoa`, `smallvec`, `crc32fast`;
the dependencies were then compiled by plain cg_clif) also passed (unit tests and a doctest, same outcomes as `cargo test`;
checked with panic=abort).

### Atomics, `bmask`, `fence`, and the vendored real-world crates (agent/fv-fallback)

`atomic_load`/`atomic_store`/`atomic_rmw`/`atomic_cas`/`fence` and `bmask` compile since
agent/fv-fallback: the Cranelift non-LSE lowering (cg_clif's aarch64 flags have `has_lse=0`),
i.e. `ldar`/`stlr` and the `atomic_rmw_loop`/`atomic_cas_loop` LL/SC pseudo-instructions
(`ldaxr`/`stlxr` loops over the fixed registers x24–x28), `csetm` for `bmask`, `dmb ish` for
`fence` — all encode-checked byte-for-byte against llvm-mc and differentially executed
against Cranelift-native on the atomic/bmask/fence runtests. All of them are in E and inside
`E2E.backend_correct_final` (single-threaded Arm model, `docs/decisions/arm-model.md`,
"Atomics"; `atomic_rmw`/`atomic_cas` since stage B). The stack-slot allocator rejects the loop
pseudo-instructions (regalloc2, the default, handles their fixed registers).

`examples/vendor` vendors dep-free crates.io crates (`crc32fast`, `itoa`, `memchr`, `hex`,
`bitflags`, `cfg-if`, `once_cell`) plus a `harness` crate with reference-value tests, to
measure and drive out fallbacks on real code. Vendor patches: dev-dependencies pruned,
`quickcheck!` blocks replaced by deterministic LCG `#[test]`s, itoa's optional `no-panic`
dependency removed, the aarch64-specialized crc32fast tests dropped (their
`stable_arm_crc32_intrinsics` cfg was not set under `cargo fv`, which made the test set differ
between `cargo test` and `cargo fv test`; the cause, found in agent/fv-deps, was the build
script's `$RUSTC --version` failing silently, see *Troubleshooting*, now fixed). The `once_cell` `race` module is what exercises
the atomics. Release-mode functions whose unoptimised CLIF references a data object that
Cranelift's optimiser removed from cg_clif's object (a dead panic path's `Location`, …) are
retried with the `.opt.clif` dump (`docs/research/rust-route.md`, "agent/fv-fallback"), which
matches the code cg_clif actually emitted.

Results (`cargo fv build` then `cargo fv report`; "unwind" = the default panic=unwind with the
landing-pad cg_clif, whose landing-pad fallbacks are the unwinding design, see above;
"abort" = `--panic-abort`, the configuration of the "before" measurements):

| workspace | profile | panic | functions | verified | unverified | fallback | of which landing pad | of which skip |
|---|---|---|---|---|---|---|---|---|
| fv-demo | debug | unwind | 478 | 300 | 97 | 81 | 78 | 3 (`metadata.fv.skip`) |
| fv-demo | release | unwind | 325 | 185 | 63 | 77 | 74 | 3 |
| survey | debug | unwind | 460 | 350 | 55 | 55 | 55 | — |
| survey | release | unwind | 245 | 159 | 39 | 47 | 47 | — |
| vendor | debug | unwind | 625 | 458 | 126 | 41 | 41 | — |
| vendor | release | unwind | 256 | 147 | 78 | 31 | 31 | — |
| fv-demo | debug | abort | 479 | 351 | 125 | 3 | — | 3 |
| fv-demo | release | abort | 320 | 227 | 90 | 3 | — | 3 |
| survey | debug | abort | 454 | 394 | 60 | 0 | — | — |
| survey | release | abort | 239 | 195 | 44 | 0 | — | — |
| vendor | debug | abort | 625 | 491 | 134 | 0 | — | — |
| vendor | release | abort | 250 | 162 | 88 | 0 | — | — |

Before agent/fv-fallback (the same builds, panic=abort): fv-demo debug 2 fallbacks (skip),
fv-demo release 7 (5 missing `allocNNN`, 2 skip), survey release 13 (all missing `allocNNN`),
vendor debug 10 (9× atomics/bmask/fence unsupported), vendor release 16 (8 missing
`allocNNN`, 8 atomics/bmask/fence). The missing-`allocNNN` fallbacks are gone (`.opt.clif`
retry), and every atomic/bmask/fence function compiles (flagged unverified: vendor 9 debug,
7–8 release). The only fallbacks left are `metadata.fv.skip` and, under panic=unwind,
landing pads. `examples/compare.sh examples/{fv-demo,survey,vendor}` (debug and `--release`)
report the same test outcomes as `cargo test` (fv-demo 18/18, survey 53/53, vendor 189/189).

### Thread-local storage and dead blocks (agent/fv-lcheck-tls)

* **`tls_value`** (the `thread_local!` accessors: `symbol tls` global values) compiles, flagged
  unverified ("tls_value (outside backend_correct)"; verified since agent/stack-tls-proof,
  see above). The lowering is Cranelift's for cg_clif's
  `tls_model=elf_gd`: `ElfTlsGetAddr`, the TLSDESC sequence `adrp x0, :tlsdesc:v` /
  `ldr xT, [x0, :tlsdesc_lo12:v]` / `add x0, x0, :tlsdesc_lo12:v` / `blr xT` (relocations
  `R_AARCH64_TLSDESC_ADR_PAGE21`/`LD64_LO12`/`ADD_LO12`/`CALL`, the variable an `STT_TLS`
  symbol), then `mrs xT, tpidr_el0` and `add x0, x0, xT`; x0 is a fixed def and xT an early
  def (the resolver preserves every other register). The code and relocations are identical
  to cg_clif's and to `llvm-mc`'s (`lean-backend-encode-check.sh`, `corpus/clif-regress/tls_elf_gd.clif`
  and random forms), and `rust-lld` relaxes the sequence in the static executable
  (`movz`/`movk`/`nop`/`nop`). The variable of each `tls_value` is the symbol of its
  `tls` global value's declaration in the dump's external-name table (`clif-decode`).
* **Dead blocks.** The lowering validator (`lowerCheck`) rejected functions with blocks that
  have no path from the entry (cg_clif's dead cleanup blocks, e.g. the test instances of
  `once_cell::imp::…::initialize::{closure#0}`): its availability dataflow gave such a block
  every value of the function at its entry, including values computed from the block's own
  results, which fails the certificate's closure condition. The dataflow now keeps a value at
  a block entry only if its definition's operands are available there too. The lowering was
  correct; the certificate and its soundness proof (`lowering_of_check`, generic in the
  entry-value lists) are unchanged. Regression file: `corpus/clif-regress/dead_cleanup.clif`
  (in `lean-e2e-check`'s default corpus).

`cargo fv test --no-run` then `cargo fv report` (panic=unwind), before → after:

| workspace | profile | functions | verified | fallback before | fallback after | tls_value (unverified) |
|---|---|---|---|---|---|---|
| fv-demo | debug | 1346 | 823 | 6 (skip) | 6 (skip) | 4 |
| fv-demo | release | 953 | 544 | 6 (skip) | 6 (skip) | 4 |
| survey | debug | 3179 | 1932 | 0 | 0 | 0 |
| survey | release | 2208 | 1361 | 0 | 0 | 0 |
| vendor | debug | 4399 | 2545 (2533 before) | 15 (12 lowerCheck, 3 TLS) | 0 | 3 |
| vendor | release | 3082 | 1569 | 3 (TLS) | 0 | 3 |

(fv-demo's counts include the new `tls` module.) `examples/compare.sh` reports SAME for
fv-demo 19/19, survey 53/53 and vendor 189/189, debug and `--release`.

### Dependencies (agent/fv-deps)

Since agent/fv-deps every crate compiled for the target goes through the Lean backend, not
only the workspace members. In examples/deps, `cargo fv test` compiles 42 dependency packages
with the Lean backend; the 6 host-only packages (the proc macro `serde_derive` with
`proc-macro2`/`quote`/`syn`/`unicode-ident`, and `autocfg`, a build dependency) and every
build script stay plain rustc. A from-scratch `cargo fv test --no-run` of examples/deps
takes about 45–60 s (32 CPUs).

`examples/compare.sh` (LLVM `cargo test` vs `cargo fv test`, test by test) reports SAME for
fv-demo 19/19, survey 53/53, vendor 189/189 and deps 16/16, debug and `--release`, and for
deps also with `--trap-replaced` (debug and `--release`). fv-demo, survey and vendor have no
non-member dependencies (vendor's crates are workspace members), so their numbers did not
change.

Per package (`cargo fv test --no-run`, panic=unwind; units of the same package summed: e.g.
deps-demo's lib, bin and test harnesses, which also hold the monomorphised generic code of the
dependencies they instantiate):

| package | | debug: functions / verified / unverified / fallback | release: functions / verified / unverified / fallback |
|---|---|---|---|
| deps-demo | member | 4056 / 4028 / 0 / 28 | 3713 / 3676 / 0 / 37 |
| aho-corasick | dep | 2063 / 2063 / 0 / 0 | 1268 / 1268 / 0 / 0 |
| allocator-api2 | dep | 17 / 17 / 0 / 0 | 7 / 7 / 0 / 0 |
| arrayvec | dep | 1 / 1 / 0 / 0 | 1 / 1 / 0 / 0 |
| base64 | dep | 142 / 142 / 0 / 0 | 57 / 57 / 0 / 0 |
| bitflags | dep | 74 / 74 / 0 / 0 | 28 / 28 / 0 / 0 |
| block-buffer | dep | 1 / 1 / 0 / 0 | 1 / 1 / 0 / 0 |
| byteorder | dep | 3 / 3 / 0 / 0 | 2 / 2 / 0 / 0 |
| chacha20 | dep | 79 / 79 / 0 / 0 | 35 / 35 / 0 / 0 |
| const-oid | dep | 110 / 110 / 0 / 0 | 42 / 42 / 0 / 0 |
| cpufeatures | dep | 1 / 1 / 0 / 0 | 1 / 1 / 0 / 0 |
| crc32fast | dep | 124 / 124 / 0 / 0 | 80 / 80 / 0 / 0 |
| crypto-common | dep | 1580 / 1580 / 0 / 0 | 544 / 544 / 0 / 0 |
| digest | dep | 3 / 3 / 0 / 0 | 3 / 3 / 0 / 0 |
| foldhash | dep | 29 / 29 / 0 / 0 | 12 / 12 / 0 / 0 |
| getrandom | dep | 97 / 97 / 0 / 0 | 49 / 49 / 0 / 0 |
| hashbrown | dep | 45 / 45 / 0 / 0 | 14 / 14 / 0 / 0 |
| hex | dep | 26 / 26 / 0 / 0 | 4 / 4 / 0 / 0 |
| hybrid-array | dep | 1 / 1 / 0 / 0 | 1 / 1 / 0 / 0 |
| indexmap | dep | 4 / 4 / 0 / 0 | 2 / 2 / 0 / 0 |
| itoa | dep | 47 / 47 / 0 / 0 | 13 / 13 / 0 / 0 |
| libc | dep | 27 / 27 / 0 / 0 | 11 / 11 / 0 / 0 |
| memchr | dep | 245 / 245 / 0 / 0 | 106 / 106 / 0 / 0 |
| num-bigint | dep | 1051 / 1024 / 0 / 27 | 626 / 610 / 0 / 16 |
| num-integer | dep | 235 / 208 / 0 / 27 | 90 / 77 / 0 / 13 |
| num-traits | dep | 74 / 60 / 0 / 14 | 34 / 32 / 0 / 2 |
| rand | dep | 318 / 302 / 0 / 16 | 182 / 182 / 0 / 0 |
| rand_core | dep | 10 / 10 / 0 / 0 | 0 / 0 / 0 / 0 |
| regex | dep | 429 / 429 / 0 / 0 | 638 / 638 / 0 / 0 |
| regex-automata | dep | 5039 / 5039 / 0 / 0 | 3673 / 3671 / 0 / 2 |
| regex-syntax | dep | 3015 / 3015 / 0 / 0 | 2025 / 2025 / 0 / 0 |
| ryu | dep | 61 / 55 / 0 / 6 | 12 / 10 / 0 / 2 |
| serde | dep | 123 / 121 / 0 / 2 | 98 / 97 / 0 / 1 |
| serde_core | dep | 236 / 228 / 0 / 8 | 177 / 170 / 0 / 7 |
| serde_json | dep | 1177 / 1127 / 0 / 50 | 721 / 689 / 0 / 32 |
| sha2 | dep | 222 / 214 / 0 / 8 | 168 / 163 / 0 / 5 |
| smallvec | dep | 15 / 15 / 0 / 0 | 8 / 8 / 0 / 0 |
| tiny-keccak | dep | 71 / 71 / 0 / 0 | 38 / 38 / 0 / 0 |
| typenum | dep | 12 / 12 / 0 / 0 | 5 / 5 / 0 / 0 |
| zmij | dep | 158 / 147 / 0 / 11 | 98 / 91 / 0 / 7 |
| **your crate(s)** | | 4056 / 4028 / 0 / 28 | 3713 / 3676 / 0 / 37 |
| **dependencies** | | 16965 / 16796 / 0 / 169 | 10874 / 10787 / 0 / 87 |
| **total** | | 21021 / 20824 / 0 / 197 | 14587 / 14463 / 0 / 124 |

Reasons, by count (debug / release):

| reason | your crate(s) | dependencies |
|---|---|---|
| fallback: `unsupported: type f64` / `f32` (floats: serde_json, ryu/zmij float formatting, num-traits/num-bigint float conversions, rand's float distributions) | 28 / 37 | 159 / 78 |
| fallback: `unsupported: type i64x2` / `i32x4` (NEON SIMD: sha2's `vsha256*`/`vsha512*` intrinsics and `aarch64_sha2::compress`, zmij `to_bcd_4x4`) | — | 9 / 6 |
| fallback: `unsupported: opcode f64const` (serde_json `parse_exponent_overflow`) | — | 1 / 1 |
| fallback: `` `iconcat.i64 …` is not in E `` (regex-automata `meta::wrappers::…::new`, release: the function has `i128` values *and* atomics, which `Opt.Legalize128` does not legalise — "legalize128: atomics are not legalised" — so the backend sees the raw `iconcat`) | — | 0 / 2 |

Until #1057 also 3 / 2 unverified (validation budget: `sha2::sha{256,512}::soft::unroll::compress_block`,
debug also `tiny_keccak::keccakf::keccakf`, fully unrolled rounds); since #1057 they are verified
(debug and `--release`) and, under `--lean-link --verified`, inside the executables' regions.
All of these are the hard cases (floats, SIMD, i128 together with atomics); no cheap
unsupported construct was left. Every other dependency function is
verified (`E2E.backend_correct_final`; `try_call` functions for their normal returns).

**The dependencies' Lean code runs.** Each executable's `exe` line attributes its functions
through the link map. Debug, `tests/crates.rs`: 21682 functions, 19808 Lean-compiled (members
3052, dependencies 16756, e.g. regex-automata 5039, regex-syntax 3015, aho-corasick 2063,
crypto-common 1580, serde_json 1127, num-bigint 1024), 142 cg_clif fallbacks, 1732 prebuilt
(std/core/alloc, compiler_builtins, musl libc). Under `--trap-replaced` (cg_clif's copy of
every Lean-compiled function, members and dependencies, is a trap) the 16 tests pass, and
`scripts/fv-exec-trace.py` on that build's `tests/crates.rs` harness counts the functions the
run executed (debug; release in parentheses):

| crate | Lean-compiled functions executed | other functions executed |
|---|---|---|
| regex-automata | 2421 (1501) | 0 (2) |
| regex-syntax | 1578 (878) | 0 (0) |
| aho-corasick | 870 (370) | 0 (0) |
| serde_json | 420 (134) | 15 (4) |
| num-bigint | 268 (113) | 8 (2) |
| regex | 141 (247) | 0 (0) |
| memchr | 118 (7) | 0 (0) |
| rand | 103 (release: inlined into the harness) | 0 |
| zmij | 82 (53) | 10 (9) |
| sha2 | 73 (62) | 16 (33) |
| tiny-keccak | 59 (27) | 0 (0) |
| crc32fast | 47 (31) | 1 (1) |
| the test harness itself (`crates`) | 1804 (1566) | 22 (23) |
| std (prebuilt) | 0 | 410 (388) |

("other" in a dependency = its float/SIMD fallbacks, e.g. sha2's NEON SHA instructions, which
the CPU qemu emulates has.)

## Limitations

* Target `aarch64-unknown-linux-musl` only. The host is x86_64, so executables run under
  qemu. Executables are linked by `lean-ld` with `--lean-link`/`--lean-ld` (rust-lld when it
  rejects the inputs), otherwise by `rust-lld`; relocatable merges always use `rust-lld -r`.
* Every crate compiled for the target goes through the Lean backend (`--members-only` and
  skip-deps restrict it); std is the prebuilt LLVM one unless `--build-std`, which compiles
  its Rust crates too (compiler_builtins and musl libc stay outside; docs/plans/std.md for the
  measurements: 99 % of std's functions verified, the rest floats; the binary check's cost on
  ~30k functions is the open item).
* panic=unwind: full unwinding semantics (`Drop` during unwinding, `catch_unwind` in the crate)
  need the unwinding build of the patched cg_clif (Install, 5). The
  landing pads of Lean-compiled functions and their LSDA are compiled but not verified: the
  theorem covers `try_call`s up to the normal return only.
* Library crate types `lib`/`rlib`, binaries and test harnesses. `dylib`, `cdylib`,
  `staticlib` and proc macros build with plain cg_clif.
* `RUSTFLAGS` from the environment are kept (with ours appended). `build.rustflags` from
  `.cargo/config.toml` is overridden, as with any `RUSTFLAGS`.
* Debug info describes cg_clif's code, not the Lean code.
* Doctests are compiled by rustdoc with LLVM (with `-Cpanic=abort` under `--panic-abort`) and
  linked against the member crate's Lean-compiled rlib.
* The calling conventions of the two backends must agree. cargo fv found one mismatch:
  lean-backend passed the arguments after an sret pointer from x1 instead of x0. That is
  fixed in the backend (f52e514), and fv-demo's `sret_interop` is the regression test.
  i128 register pairs, more than 8 (stack-passed) arguments and `uext`/`sext` narrow
  arguments were spot-checked against Cranelift and agree.
* In an optimised build (`opt_level` other than `none` in the dumps' header: `--release`, or a
  profile raising `opt-level`) the functions are compiled from the unoptimised CLIF, so the
  theorems are about it and the code is in general not stock's (*Optimised builds*, #1119). A
  function whose unoptimised CLIF references a symbol that Cranelift's optimiser removed from
  cg_clif's object is retried from its `.opt.clif` (*How it works*, step 4) and falls back only
  if that retry fails too.

## Stock Cranelift compiler-output comparison

`bash scripts/stock-compiler-comparison.sh --out target/stock-comparison-new`
builds the pinned allocator, Lean backend and instrumented stock compiler, runs
validation, then inventories all official Cranelift filetests and compares literal
function code/relocations under their declared settings. Unsupported settings and
unknown execution metadata remain gaps; this does not claim full CI equivalence.
See [STOCK-COMPILER-COMPARISON.md](STOCK-COMPILER-COMPARISON.md) for prerequisites,
the precise contract, retained artifacts, progress tracking and baseline results.

On a real crate, `scripts/stock-crate-parity.py` compares the Lean backend's code with the
code stock Cranelift (cg_clif) generated for the same functions: after
`cargo fv test --keep-temps`, `python3 scripts/stock-crate-parity.py [--json OUT] [--diffs DIR]
target/fv/<mode>/tmp` compares, per codegen unit and function, `lean.o` with cg_clif's
`cgclif.o` (exact bytes and relocations) and attributes the differing instructions to causes
(frame, slot layout, register allocation, dead `cset`, branch layout, instruction selection;
a heuristic on `llvm-mc` disassembly; `FV_LLVM_MC`, else LLVM 18's or the `llvm-mc` on `PATH`).
The full gate measures fv-demo and survey on `main` this way, and the daily digest (#46)
reports the counts and lost matches with the filetest comparison
([STOCK-COMPILER-COMPARISON.md](STOCK-COMPILER-COMPARISON.md#daily-change-reports)).
Cause analysis: #557.
Crate parity is the second of the two stock-parity metrics; the first is the filetest
comparison above, which CI runs on every PR. A parity PR reports both
([STOCK-COMPILER-COMPARISON.md](STOCK-COMPILER-COMPARISON.md#two-parity-metrics), `AGENTS.md`).

## Checking an edit: which loop to use

Measured on clifv (2026-10-30/31, 16-vCPU orb, `LEAN_NUM_THREADS=2`):

1. **Default: the Lean language server**, for agents through
   [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp) (`uvx lean-lsp-mcp`, run from the
   worktree root). After an edit it re-elaborates from the edited declaration on and reports
   that declaration's diagnostics first. Build the file's imports before opening it
   (`scripts/lake-serial-build.py <its imports>`). The diagnostics for the edited declaration
   arrive in 0.2 s (warm) to 2 s in `FV.Clif.Syntax` or `FV.Backend.Regalloc`, 6–9 s in
   `FV.Backend.Proof.IselTerms`, and 25–27 s in `FV.Opt.Proof.RuleArith5`, whose whole-file check
   takes about 17 min. On every same-file case tried, it agreed with `lake build`. An open heavy
   proof file can hold 12–13 GB.
2. **Heavy files: turbo-lean** (next section). It re-checks one theorem with earlier ones stubbed,
   using about 0.3 GB instead of 12 GB. A pass is not a proof of the module.
3. **Small files only: `lake env lean <file>`.** It re-checks the whole file every time: 1.6–14 s for
   the backend files above, about 18 min for `RuleArith5`.
4. **Before a commit: `scripts/lake-serial-build.py <module>` with its importers** (or the per-PR
   gate). Neither fast loop re-checks other files. For example, an edit to `FV.Clif.Syntax`
   leaves about 4,400 modules out of date.

## Fast proof-edit loop for agents (`turbo-lean check`, optional)

To iterate on one theorem in a heavy proof module without rebuilding the module (KillTab
1,697 s → 0.1 s per edit; see `docs/research/turbo-lean.md`):

```bash
# binary: ~/.local/bin/turbo-lean (built from ~/.local/share/turbo-lean/src, turbo-lean ded00b8)
# if missing, rebuild it there (not in /tmp: reboots wipe /tmp):
#   git clone https://github.com/Th0rgal/turbo-lean ~/.local/share/turbo-lean/src
#   cd ~/.local/share/turbo-lean/src && git checkout ded00b8 && (cd lean && lake build) \
#     && cargo build --release -p turbo-lean && ln -sf "$PWD/target/release/turbo-lean" ~/.local/bin/
lake build <imports of the module>          # dependencies must be built (shared cache)
# set all three before the first check (the background worker reads them when it starts):
export TURBO_LEAN_TIMEOUT_MS=3600000        # the worker's default limit is 30 s
export TURBO_LEAN_HOME=/tmp/<name>_turbo
export TURBO_LEAN_TELEMETRY=off             # on by default: mcp/fast-check send telemetry to telemetry.thomas.md
FV_MEMCAP=8G LEAN_NUM_THREADS=2 scripts/memcap.sh \
  ~/.local/bin/turbo-lean --json check FV/Backend/Proof/KillTab.lean --decl nop_rhs
# edit the proof, rerun the same command: only that theorem is re-elaborated
```

- Earlier theorems of the file are replaced by `sorry`, and verdicts are cached, so a pass is
  **not** a proof of the module. Before a PR, run the normal `lake build` and axiom audits.
- If the edited theorem is itself the expensive one (a large `decide +kernel`), it costs as much
  as in lake. Theorems using `native_decide` are always rejected.
- The first call leaves `turbo-lean serve` and `turbo_zygote` daemons running (1–4 GB each).
  When you are done, kill those PIDs (yours only: they are in your memcap scope's
  `cgroup.procs`).

## Troubleshooting

* `no such command: fv`: put `rust/target/release` on `PATH`.
* `… missing (FV_ROOT=…)`: build the named tool (see Install).
* `toolchain … not found`: install the nightly with the component and target (Install, 1).
* `--panic-abort`: a `should_panic` test fails with an exec error: register qemu with
  binfmt_misc (Install, 2).
* `catch_unwind` does not catch or `Drop` does not run during unwinding: `FV_CG_CLIF` names a
  cg_clif built without the `unwinding` feature (the summary's `panic=` line says which); use
  `target/cg_clif/unwind/` (Install, 5).
* Every function falls back with `decode: no external-name table`: `FV_CG_CLIF` names a cg_clif
  without the patch; build it with `scripts/build-cg-clif.sh` (Install, 5).
* A build script that runs `$RUSTC` (libc, crc32fast, serde, …) fails with `libLLVM….so: cannot
  open shared object file`, or silently sets different `cfg`s than under `cargo test`: fixed in
  agent/fv-deps. `cargo fv` started through another toolchain's rustup proxy (a
  `rust-toolchain.toml` above the crate, e.g. this repository's) inherited that toolchain's
  `LD_LIBRARY_PATH`; cargo puts the nightly's `rustlib/<host>/lib` (with a `librustc_driver`
  when `rustc-dev` is installed) first for build scripts, and the nightly rustc then could not
  find its libLLVM. `cargo fv` now puts the pinned toolchain's `lib/` first.
* A function falls back and you want to know why: `cargo fv report --functions`, or
  `target/fv-report.json`. `--keep-temps` keeps the normalised CLIF (`split/`), the
  per-function objects (`o/`) and the merge inputs in `target/fv/<mode>/tmp/<tag>/`.
* A test fails under `cargo fv test` but passes under `cargo test`: bisect with
  `FV_SKIP=<path substring>` / `FV_ONLY=…` (or `FV_SKIP_DEPS=<package>` for a dependency);
  changing them rebuilds every target crate. Then look at
  the function's CLIF and `llvm-objdump -d` of its object in `--keep-temps`. That is how the
  sret mismatch was found.
