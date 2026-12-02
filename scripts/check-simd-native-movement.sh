#!/usr/bin/env bash
# Exercises emitted native code, not verified executable admission.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export OMP_NUM_THREADS=2 OMP_THREAD_LIMIT=2 LEAN_NUM_THREADS=2 FV_MEMCAP=12G

cat > "$d/witness.lean" <<'LEAN'
import FV.Backend.Asm
import FV.Backend.Regalloc
import FV.E2E.NativeQABI
import FV.E2E.NativeReceiptRun
import FV.Front.Raw

open Backend

def checked {α : Type} (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def prepared (src : List String) : Except String VCode := do
  let f ← (Front.Raw.parseFunction src).mapError reprStr
  let vc ← lowerFunctionWithQMem true f
  let (ctx, _, _) ← buildCtx f true
  let some entry := f.blocks.head? | throw "missing source entry"
  let some block := vc.blocks[0]? | throw "missing VCode entry"
  let some (MInst.args pins) := block.insts[0]? | throw "missing argument pins"
  let (locs, area) ← sigArgLocsWithQMem true f.sig
  let dests := entry.params.map Prod.fst
  unless E2E.nativeEntryStaticB f ctx id vc locs area dests pins do
    throw "native ABI entry verification rejected emitted VCode"
  if E2E.nativeEntryStaticB f ctx id vc locs area (dests.drop 1) pins then
    throw "native ABI entry verification accepted a missing argument"
  if E2E.nativeEntryStaticB f ctx id vc locs area dests.reverse pins then
    throw "native ABI entry verification accepted reordered destinations"
  prepareChecked vc

def main (args : List String) : IO Unit := do
  let rf ← checked ((Front.Raw.parseFunction [
    "function %qreceipts(i64, i32, i8x16) -> i32x4 {",
    "block0(v0: i64, v1: i32, v2: i8x16):",
    "v3 = load.i8x16 notrap v0", "v4 = select v1, v3, v2",
    "v5 = bitcast.i32x4 v4", "return v5", "}"]).mapError reprStr)
  let body ← checked (E2E.lowerNativeCheckedBody rf)
  let #[load, sel, cast] := body.state.receipts
    | throw (IO.userError "missing native statement receipts")
  unless E2E.nativeBodyReadyB body && E2E.nativeBodyBoundsB body do
    throw (IO.userError "rejected actual load/select/bitcast receipts")
  unless E2E.nativeBodyDefsB body do
    throw (IO.userError "rejected actual native receipt definitions")
  unless E2E.nativeEntryBoundB body [0, 1, 2] do
    throw (IO.userError "rejected actual entry registers")
  if E2E.nativeEntryBoundB body [load.before.nextVreg + body.state.alias.size] then
    throw (IO.userError "accepted an entry register in the temporary range")
  let some entry := rf.blocks.head? | throw (IO.userError "missing source entry block")
  unless E2E.nativeEntryDFGB body.ctx entry do
    throw (IO.userError "rejected actual entry parameter types")
  if E2E.nativeEntryDFGB body.ctx { entry with params := (0, .i32) :: entry.params.drop 1 } then
    throw (IO.userError "accepted an entry parameter with the wrong type")
  unless E2E.nativeBlockLayoutB body 0 0 load.offset do
    throw (IO.userError "rejected actual native receipt layout")
  if E2E.nativeBlockLayoutB body 0 0 (load.offset + 1) then
    throw (IO.userError "accepted a statement entry shifted past the first receipt")
  let live := E2E.nativeProjectedAvailability body
  unless E2E.nativeProjectedCFGB body live && E2E.nativeProjectedLayoutB body load.offset do
    throw (IO.userError "rejected availability for load/select/bitcast")
  if E2E.nativeProjectedCFGB body (fun bi j => if j = 0 then (live bi j).filter (· != 0) else live bi j) then
    throw (IO.userError "accepted availability missing the load address")
  let some (_, loadStmt) := (Backend.Proof.Driver.nativeSourceStmts rf).head?
    | throw (IO.userError "missing source load")
  if E2E.nativeStatementReadyB body loadStmt { load with trace := 0 :: load.trace } then
    throw (IO.userError "accepted a tampered memory selector trace")
  if E2E.nativeNextBoundB body sel { cast with before := { cast.before with nextVreg := sel.before.nextVreg } } then
    throw (IO.userError "accepted a freshness bound overlapping the previous result")
  let jf ← checked ((Front.Raw.parseFunction [
    "function %qjump(i8x16, i8x16) -> i8x16 {",
    "block0(v0: i8x16, v1: i8x16):", "jump block1(v0)",
    "block1(v2: i8x16):", "return v2", "}"]).mapError reprStr)
  let jump ← checked (E2E.lowerNativeCheckedBody jf)
  unless E2E.nativeTermsB jump do
    throw (IO.userError "rejected static vector jump and return blocks")
  unless E2E.nativeProjectedCFGB jump (E2E.nativeProjectedAvailability jump) &&
      E2E.nativeProjectedLayoutB jump 1 && E2E.nativeProjectedNoEntryB jf do
    throw (IO.userError "rejected availability or layout for native vector edge")
  let resolve := lowerFunction.resolve jump.state.alias (jump.state.alias.size + 1)
  unless E2E.nativeJumpB jf jump.ctx jump.vcode resolve 0 1 do
    throw (IO.userError "rejected actual vector jump")
  let #[fromBlock, toBlock] := jump.vcode.blocks
    | throw (IO.userError "missing direct jump blocks")
  let wrong := { jump.vcode with blocks := #[{ fromBlock with branchArgs := #[.vreg 1 .float] }, toBlock] }
  if E2E.nativeJumpB jf jump.ctx wrong resolve 0 1 then
    throw (IO.userError "accepted substituted vector jump argument")
  let some target := jf.blocks[1]? | throw (IO.userError "missing source jump target")
  let aliases := jump.state.alias
  unless E2E.nativeEdgeAliasesB aliases (aliases.size + 1) target do
    throw (IO.userError "rejected actual vector jump aliases")
  if E2E.nativeEdgeAliasesB #[some 1, some 2, none] 4 target then
    throw (IO.userError "accepted an alias chain capturing a destination parameter")
  let cf ← checked ((Front.Raw.parseFunction [
    "function %qbranch(i32, i8x16, i8x16) -> i8x16 {",
    "block0(v0: i32, v1: i8x16, v2: i8x16):", "brif v0, block1(v1), block1(v2)",
    "block1(v3: i8x16):", "return v3", "}"]).mapError reprStr)
  let branched ← checked (E2E.lowerNativeCheckedBody cf)
  unless E2E.nativeBrifB branched 0 do
    throw (IO.userError "rejected static vector conditional block")
  let [branch, join] := cf.blocks | throw (IO.userError "missing source conditional blocks")
  let Clif.Terminator.brif _ yes no := branch.term | throw (IO.userError "missing source brif")
  let g := lowerFunction.resolve branched.state.alias (branched.state.alias.size + 1)
  let some vbranch := branched.vcode.blocks[0]? | throw (IO.userError "missing VCode conditional block")
  unless E2E.nativeBrifTestB g 0 .i32 vbranch do
    throw (IO.userError "rejected actual i32 conditional test")
  if E2E.nativeBrifTestB g 0 .i64 vbranch || E2E.nativeBrifTestB g 1 .i32 vbranch then
    throw (IO.userError "accepted conditional test with wrong width or operand")
  let df ← checked ((Front.Raw.parseFunction [
    "function %qdirect(i32, i8x16) -> i8x16 {",
    "block0(v0: i32, v1: i8x16):", "brif v0, block1, block2(v1)",
    "block1:", "return v1", "block2(v2: i8x16):", "return v2", "}"]).mapError reprStr)
  let direct ← checked (E2E.lowerNativeCheckedBody df)
  let [start, endBlock, _] := df.blocks | throw (IO.userError "missing direct conditional blocks")
  let Clif.Terminator.brif _ plain split := start.term | throw (IO.userError "missing mixed brif")
  let dg := lowerFunction.resolve direct.state.alias (direct.state.alias.size + 1)
  unless E2E.nativeDirectArmB direct.ctx direct.vcode dg plain endBlock 0 0 1 do
    throw (IO.userError "rejected empty direct conditional edge")
  if E2E.nativeDirectArmB direct.ctx direct.vcode dg plain endBlock 0 1 1 ||
      E2E.nativeDirectArmB direct.ctx direct.vcode dg split endBlock 0 0 1 then
    throw (IO.userError "accepted wrong arm or nonempty direct copy")
  let checkEdge := E2E.nativeBrifArmB branched.ctx branched.vcode branched.state.alias
    (branched.state.alias.size + 1)
  unless checkEdge yes join 0 0 1 && checkEdge no join 0 1 1 do
    throw (IO.userError "rejected actual vector conditional edges")
  if checkEdge no join 0 0 1 || checkEdge yes join 0 1 1 then
    throw (IO.userError "accepted swapped vector conditional arguments")
  let f ← checked ((Front.Raw.parseFunction [
    "function %qselect64(i64, i8x16, i8x16, i64) -> i8x16 {",
    "block0(v0: i64, v1: i8x16, v2: i8x16, v3: i64):", "v4 = select v0, v1, v2", "return v4", "}"]).mapError reprStr)
  let (ctx, _, st) ← checked (buildCtx f true)
  let (some cond, st', _) ← checked (runTerm ctx "is_nonzero_cmp" [.value 0] st)
    | throw (IO.userError "no i64 select condition")
  unless E2E.nativeNotZero64B ctx st st' 0 cond do
    throw (IO.userError "rejected actual i64 select condition")
  if E2E.nativeNotZero64B ctx st st' 3 cond then
    throw (IO.userError "accepted i64 select condition for the wrong argument")
  let (some out, selected, _) ← checked (runTerm ctx "lower" [.inst 0] st)
    | throw (IO.userError "no i64 vector select lowering")
  unless E2E.nativeSelectDirectB .size64 ctx st selected 0 1 2 out do
    throw (IO.userError "rejected actual i64 vector select lowering")
  if E2E.nativeSelectDirectB .size64 ctx st selected 0 2 1 out then
    throw (IO.userError "accepted swapped vector select sources")
  let bf ← checked ((Front.Raw.parseFunction ["function %qbitcast(i8x16) -> i32x4 {",
    "block0(v0: i8x16):", "v1 = bitcast.i32x4 v0", "return v1", "}"]).mapError reprStr)
  let (bctx, _, bst) ← checked (buildCtx bf true)
  let (some bout, bst', _) ← checked (runTerm bctx "lower" [.inst 0] bst)
    | throw (IO.userError "no vector bitcast lowering")
  let some (Clif.Inst.bitcast _ flags x) := bctx.insts[0]?.bind (·.clif)
    | throw (IO.userError "missing vector bitcast source")
  unless E2E.nativeBitcastB flags x bst bst' bout do
    throw (IO.userError "rejected actual identity vector bitcast")
  if E2E.nativeBitcastB flags (x + 1) bst bst' bout then
    throw (IO.userError "accepted aliased result from the wrong source")
  let tys := String.intercalate ", " (List.replicate 9 "i8x16")
  let decls := String.intercalate ", " ((List.range 9).map fun n => s!"v{n}: i8x16")
  let vs := String.intercalate ", " ((List.range 9).map fun n => s!"v{n}")
  let callee ← checked (prepared [s!"function %qcallee({tys}) -> i8x16 " ++ "{",
    "fn0 = %qshim(i64, i8x16) system_v", s!"block0({decls}):", "v9 = iconst.i64 17",
    "call fn0(v9, v0)", "return v8", "}"])
  let caller ← checked (prepared [s!"function %qcaller({tys}) -> i8x16 " ++ "{",
    s!"fn0 = %qcallee({tys}) -> i8x16 system_v", s!"block0({decls}):",
    s!"v9 = call fn0({vs})", "return v9", "}"])
  let selSrc := ["function %qselect(i32, i8x16, i8x16) -> i8x16 {",
    "block0(v0: i32, v1: i8x16, v2: i8x16):", "v3 = select v0, v1, v2", "return v3", "}"]
  let f32 ← checked ((Front.Raw.parseFunction selSrc).mapError reprStr)
  let (ctx32, _, st32) ← checked (buildCtx f32 true)
  let (some out32, selected32, _) ← checked (runTerm ctx32 "lower" [.inst 0] st32)
    | throw (IO.userError "no i32 vector select lowering")
  unless E2E.nativeSelectDirectB .size32 ctx32 st32 selected32 0 1 2 out32 do
    throw (IO.userError "rejected actual i32 vector select lowering")
  if E2E.nativeSelectDirectB .size64 ctx32 st32 selected32 0 1 2 out32 then
    throw (IO.userError "accepted wrong comparison width for i32 select")
  let sel ← checked (prepared selSrc)
  let vcs := #[callee, caller, sel]
  let rs ← match args with
    | ["spill"] => pure (vcs.map spillAlloc)
    | ["regalloc2", bin] => do
      let answers ← checked (← runLeanRegalloc bin aarch64Env vcs)
      answers.mapM fun answer => checked (answer.bind RAResult.oracle)
    | _ => throw (IO.userError "expected spill or regalloc2 <binary>")
  unless vcs.size == rs.size do throw (IO.userError "allocator result count mismatch")
  for ((vc, rf), k) in (vcs.zip rs).toList.zipIdx do
    let _ ← checked ((checkAlloc vc rf).mapError reprStr)
    let af ← checked (lowerRFunc vc rf)
    let asm ← checked (emitFunc k af)
    IO.println asm.text
LEAN

cat > "$d/start.c" <<'C'
typedef __UINT64_TYPE__ u64;
typedef u64 V __attribute__((vector_size(16)));
extern V qcaller(V,V,V,V,V,V,V,V,V);
extern V qselect(int,V,V);
/* Check one GPR and one SIMD argument, then clobber only caller-saved bits. */
__asm__(".globl qshim\nqshim:\n"
        "cmp x0, #17\nb.ne 1f\n"
        "umov x9, v0.d[1]\nmov x10, #0x2222222222222222\ncmp x9, x10\nb.ne 1f\n"
        "movi v0.16b, #255\nins v8.d[1], xzr\nret\n"
        "1: mov x0, #2\nmov x8, #93\nsvc #0\n");
void _start(void) {
  V expected = {0x0123456789abcdefULL, 0xfedcba9876543210ULL};
  V other = {0x1111111111111111ULL, 0x2222222222222222ULL};
  V got = qcaller(other,other,other,other,other,other,other,other,expected);
  V yes = qselect(7,expected,other), no = qselect(0,expected,other);
  register long x0 __asm__("x0") = got[0] != expected[0] || got[1] != expected[1] ||
      yes[0] != expected[0] || yes[1] != expected[1] || no[0] != other[0] || no[1] != other[1];
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8) : "memory");
  __builtin_unreachable();
}
C

clang=${CLANG:-clang}
qemu=${CLIF_NATIVE_QEMU:-qemu-aarch64-static}
allocator=${LEAN_REGALLOC:-$PWD/rust/target/release/lean-regalloc}
"$clang" --target=aarch64-linux-gnu -O2 -ffreestanding -fno-builtin -fno-stack-protector \
  -c "$d/start.c" -o "$d/start.o"
for mode in spill regalloc2; do
  args=("$mode")
  if [[ $mode == regalloc2 ]]; then args+=("$allocator"); fi
  bash scripts/memcap.sh lake env lean --run "$d/witness.lean" "${args[@]}" > "$d/native.s"
  "$clang" --target=aarch64-linux-gnu -c "$d/native.s" -o "$d/native.o"
  rust-lld -flavor gnu -m aarch64elf -static -e _start "$d/start.o" "$d/native.o" -o "$d/native.elf"
  "$qemu" "$d/native.elf"
  printf '%s: ninth vector argument survived a call; both Q select outcomes matched\n' "$mode"
done
