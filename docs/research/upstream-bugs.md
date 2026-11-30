# Upstream bugs found by this project

Bugs in pinned upstream components found by differential testing or proof work. Each entry has
a self-contained reproduction and links to its report or fix where available.

## Cranelift aarch64: `atomic_cas.i32` compares all 64 bits of the expected value

- **Component:** Cranelift 0.136.1 (wasmtime v49.0.1, commit 46c23a8), aarch64 backend,
  `cranelift/codegen/src/isa/aarch64/inst/emit.rs`, `Inst::AtomicCASLoop` (around line 1747).
- **Found by:** AtomicsProof (proof of the LL/SC loop against the Arm model), 2026-10-01;
  reproduced with `clif-native` (Cranelift-native code under qemu).
- **Bug:** for `ty = I32`, the loop compares `cmp x27, x26`, the 64-bit form with no extend. The
  comment says "The top 32-bits are zero-extended by the ldaxr so we don't have to use UXTW",
  which holds for x27, the loaded value. It doesn't hold for x26, the expected value: an `i32` in
  a 64-bit register has unspecified upper bits in Cranelift's aarch64 backend (e.g. the result
  of `ireduce.i32` of an `i64` is the same register). If those bits are nonzero, the comparison
  fails although the low 32 bits match, the exchange isn't performed, and the old value is
  returned. The CLIF semantics (and the Cranelift interpreter) perform the exchange. I8/I16 use
  `uxtb`/`uxth` and are correct.
- **Reproduction** (`corpus/clif-regress/atomics_loops.clif`, function `%cas32`):

  ```
  function %cas32(i64, i32, i32) -> i32, i32 {
      ss0 = explicit_slot 8
  block0(v0: i64, v1: i32, v2: i32):
      v3 = stack_addr.i64 ss0
      store.i32 v1, v3
      v4 = ireduce.i32 v0
      v5 = atomic_cas.i32 v3, v4, v2
      v6 = load.i32 v3
      return v5, v6
  }
  ; run: %cas32(0x100000005, 5, 7) == [5, 7]
  ```

  Cranelift-native returns `[5, 5]`: memory unchanged. Expected: `[5, 7]`.
  `scripts/lean-backend-filetests.sh -v corpus/clif-regress/atomics_loops.clif` shows Lean 11/11
  pass and Cranelift-native disagreeing on this run. Standalone copy:
  `corpus/upstream-bugs/cranelift-atomic-cas-i32.clif`.
- **Fix:** for I32, use the extended-register form with `uxtw` (`bit21 = 1`,
  `extend_op = 0b010000`), i.e. `cmp x27, w26, uxtw`. This is what the Lean backend emits
  (`FV/Backend/Asm.lean` `casLoopCmp`, a documented deviation from Cranelift).
- **PR (owner's fork, for review):** https://github.com/kevaundray/wasmtime/pull/1, branch
  `fix-aarch64-atomic-cas-i32`. Commit 1 adds a runtest and a precise-output test showing the
  bug (the runtest fails under qemu on aarch64); commit 2 is the fix.
- **Upstream:** [#14525](https://github.com/bytecodealliance/wasmtime/pull/14525) proposed the
  fix after our discovery. [#14712](https://github.com/bytecodealliance/wasmtime/pull/14712) fixed
  it with `cmp w27, w26` and is included in Wasmtime v51.0.0. Our v49.0.1 oracle still has the
  bug; the supported i32 CAS output remains a visible byte mismatch, not a skipped test.
- **Impact:** any `atomic_cas.i32` whose expected operand comes from a value with dirty upper
  bits. Rust code compiled with rustc_codegen_cranelift (`AtomicU32::compare_exchange`) can hit
  it when the expected value is produced by a truncation.

## Cranelift mid-end: `shifts.isle` (x << N) >> N rules build ill-typed IR for out-of-range N

- **Component:** Cranelift 0.136.1, `cranelift/codegen/src/opts/shifts.isle`, the two rules
  after the comment "(x << N) >> N == x as T_SMALL as T_LARGE" (lines 84 and 88: `sshr`/`ushr`
  of `ishl` by the same `iconst`).
- **Found by:** RulesRest (mid-end rule proofs: these two rules are the only ones found false
  under the CLIF semantics), 2026-10-03; reproduced with `clif2obj --opt-level speed`.
- **Bug:** the rules read the shift constant as a raw `u64` (`shift_u64`) and compute
  `u64_wrapping_sub (ty_bits ty) shift_u64` without masking the amount to the type width. CLIF
  shifts take the amount modulo the width, so `iconst.i64 -8` shifts an `i8` by 0. But
  `8 - 0xFFFF_FFFF_FFFF_FFF8` wraps to 16, so `shift_amt_to_type` gives `i16`, and the rule
  builds `sextend.i8 (ireduce.i16 x)` with `x : i8`. That is ill-typed (ireduce to a wider type,
  sextend to a narrower one). The original expression is just `x`.
- **Reproduction** (`corpus/upstream-bugs/cranelift-shifts-84-88.clif`):

  ```
  function %sshr_ishl_neg8(i8) -> i8 {
  block0(v0: i8):
      v1 = iconst.i64 -8
      v2 = ishl v0, v1
      v3 = sshr v2, v1
      return v3
  }
  ```

  `clif2obj --opt-level speed …` aborts: "inst7 (v8 = sextend.i8 v7): arg 0 (v7) with type i16
  failed to satisfy type set … 2 verifier errors detected. Compilation aborted." With
  `opt_level=none` it compiles and returns `x` (`clif-native`: all runs pass). With the verifier
  disabled, the ill-typed IR reaches lowering (not tried).
- **Fix:** mask the amount first (e.g. `shift_masked = shift_u64 & (ty_bits ty - 1)`, or require
  `u64_lt shift_u64 (ty_bits ty)` in an `if-let`), as the other shift rules do.
- **PR (owner's fork, for review):** https://github.com/kevaundray/wasmtime/pull/2, branch
  `fix-shifts-ishl-shr-out-of-range`. Commit 1 adds a runtest (`runtests/shift-left-right-same-amount.clif`,
  `opt_level=speed`) and `egraph/shifts.clif` cases that fail with the verifier error. Commit 2
  masks the amount with `ty_shift_mask` (as the neighbouring shift rules do) and requires the
  masked amount to be non-zero, so `T_SMALL` is always strictly narrower than `ty`. Whole
  filetests directory: 1322 tests pass. Side note in the PR: after the fix the `sshr` cases keep
  a shift by `iconst 0`, since Cranelift has no `sshr x, 0` rule (a separate missed optimisation).
- **Effect here:** none. Neither rule is in the proven allow-list, and the Lean mid-end with all
  rules (`clif-opt`) doesn't apply it to the repro: the rewrite is dropped and the `ushr` variant
  folds to `v0`, which is correct.

## Cranelift aarch64: `br_table` default edge miscompiled for jump tables over 1 MiB

Found by V6 (#65; investigation #67): `corpus/clif-large/far_branches.clif` runs correctly with the Lean
backend; Cranelift-native segfaults on the runs that take the default target of its 270000-entry
`br_table`.
- **Bug:** `Inst::JTSequence` (`cranelift/codegen/src/isa/aarch64/inst/emit.rs`, JTSequence arm) emits
  `b.hs default` as a `Branch19` (±1 MiB) and then the whole jump table inline, within one VCode
  instruction, so no island can be placed before the table. With N ≥ 262137 entries (one fewer when
  `csdb` is emitted), the veneer placed after the table is beyond 1 MiB. `MachBuffer::emit_veneer`
  (`machinst/buffer.rs`) patches the branch anyway; the range checks in `LabelUse::patch`
  (`aarch64/inst/mod.rs`) are only `debug_assert!` and the offset is masked with `& 0x7ffff`, so a
  release build silently emits a branch that wraps backwards out of the function. Same in 0.136.1
  (our pin) and wasmtime main (3be934572b).
- **Repro:** `function %f(i32) -> i32 { block0(v0): br_table v0, block2, [block1 × 262137] … }`,
  `%f(262137) == 2` segfaults under `clif-util run` (aarch64, qemu); 262136 entries pass.
- **Fix:** for tables whose size can push the default's veneer out of range, emit
  `b.lo +8; b default` (`Branch26`, ±128 MiB); small tables are unchanged (no golden changes). Hardening:
  `emit_veneer` asserts the veneer is in range, so any remaining out-of-range case panics instead of
  miscompiling (tables ≥ 128 MiB would hit the `Branch26` limit).
- **PR (owner's fork, for review):** https://github.com/kevaundray/wasmtime/pull/3, branch
  `fix-aarch64-br-table-far-default`. Commit 1 adds `machinst::buffer::test::test_jt_sequence_far_default`
  (fails before the fix: debug panic, release "default edge leaves the code"); commit 2 is the fix plus
  the assert. All aarch64 filetests (134) and the whole filetests directory (1321) pass with no golden
  changes; 398 runtests pass under qemu.
- **Effect here:** none on the Lean backend (its relaxation handles the far default, V6). The native
  side of the filetests harness reports these runs as one-side errors.

