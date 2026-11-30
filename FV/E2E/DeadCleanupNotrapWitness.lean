import FV.E2E.DeadCleanupFinal
import FV.Backend.InputScope
import FV.Backend.LinearScan

/-!
# Unused `notrap` load skip witnesses (#970)

Regression checks on actual lowering and both skip policies for the four stock
`isa/aarch64/dead-notrap-load.clif` cases, plus trapping, atomic and live-load controls.
The positive cases also exercise checked preparation and allocation, the frameless leaf checks,
emission and layout. The chain has a kernel-reduced `SkipHyp` witness on its concrete segments.
-/

namespace Backend.Proof.Driver
open Backend

private def fixture (name : String) (body : List Clif.Stmt) (result : Option Clif.ValueId := none) :
    Clif.Function :=
  { name
    sig := { params := [{ ty := .i64 }], returns := result.toList.map fun _ => { ty := .i64 } }
    blocks := [{ id := 0, params := [(0, .i64)], body, term := .ret result.toList }] }

private def alignedNotrap : Clif.MemFlags := { trapCode := none, aligned := true }

private def deadLoad : Clif.Function :=
  fixture "%dead_notrap_load" [⟨[1], .load .load .i64 alignedNotrap 0 0⟩]

private def deadUload8 : Clif.Function :=
  fixture "%dead_notrap_uload8" [⟨[1], .load .uload8 .i32 alignedNotrap 0 0⟩]

private def deadChain : Clif.Function :=
  fixture "%dead_notrap_load_chain"
    [⟨[1], .load .load .i64 { alignedNotrap with readonly := true } 0 176⟩,
     ⟨[2], .load .load .i32 alignedNotrap 1 0⟩]

private def liveAddress : Clif.Function :=
  fixture "%dead_notrap_load_live_address"
    [⟨[1], .iconst .i64 8⟩, ⟨[2], .binary .iadd .i64 0 1⟩,
     ⟨[3], .load .load .i64 alignedNotrap 2 0⟩] (some 2)

private def trappingLoad : Clif.Function :=
  fixture "%dead_trapping_load" [⟨[1], .load .load .i64 { aligned := true } 0 0⟩]

private def atomicLoad : Clif.Function :=
  fixture "%dead_atomic_load" [⟨[1], .atomicLoad .i64 alignedNotrap 0⟩]

private def liveLoad : Clif.Function :=
  fixture "%live_notrap_load" [⟨[1], .load .load .i64 alignedNotrap 0 0⟩] (some 1)

private def args : MInst := .args [(.vreg 0 .int, .x 0)]
private def justReturn : Array MInst := #[args, .rets []]

private def loadCount (vc : VCode) : Nat :=
  vc.blocks.foldl (fun n b => n + (b.insts.filter fun
    | .load .. | .loadAcquire .. => true
    | _ => false).size) 0

private def checkFixture (f : Clif.Function) (raw : Nat) (kept : Option (Array MInst)) : Bool :=
  match lowerFunction f with
  | .ok vc =>
    let expected := (kept.map (#[·])).getD (vc.blocks.map VBlock.insts)
    lowerCheck f vc && loadCount vc == raw && loadCount (skipDead f vc) == raw &&
      decide ((skipDeadNotrap f vc).blocks.map VBlock.insts = expected)
  | .error _ => false

#guard checkFixture deadLoad 1 (some justReturn)
#guard checkFixture deadUload8 1 (some justReturn)
#guard checkFixture deadChain 2 (some justReturn)
#guard checkFixture liveAddress 1 (some #[args,
  .aluRRImm12 .add .size64 (.vreg 5 .int) (.vreg 0 .int) ⟨8, false⟩,
  .rets [(.vreg 5 .int, .x 0)]])
#guard checkFixture trappingLoad 1 none
#guard checkFixture atomicLoad 1 none
#guard checkFixture liveLoad 1 none

private def checkArtifact (f : Clif.Function) (expected : Array (BitVec 32)) : Bool :=
  let artifact : Except String Bool := do
    let vc ← lowerFunction f
    let old := cleanupStageChecked true f vc
    let code := cleanupStageCheckedWith true true f vc
    if !verifiable f || !lowerCheck f vc || !removesNotrapLoads old code then
      return false
    let vcp ← prepareChecked code
    let rf ← leanAlloc vcp
    checkAlloc vcp rf
    let af₀ ← lowerRFunc vcp rf
    let af := frameless false vcp af₀
    let fa ← emitFunc 0 af
    let fb ← fa.layout
    pure (!af.frame && fa.leafChk && E2E.regArgsB f.sig &&
      Proof.formsCoveredB ⟨fa.k, af.slotBase⟩ vcp &&
      fb.words == expected && fb.relocs.isEmpty && fb.traps.isEmpty)
  artifact.toOption.getD false

#guard checkArtifact deadLoad #[0xd65f03c0]
#guard checkArtifact deadUload8 #[0xd65f03c0]
#guard checkArtifact deadChain #[0xd65f03c0]
#guard checkArtifact liveAddress #[0x91002000, 0xd65f03c0]

-- Normalize the deletion checker in the kernel on the two concrete load segments.
-- The driver tests above use the executable ISLE search to obtain these segments.
private def chainHead : MInst :=
  .load .uload64 (.vreg 3 .int) (.unsignedOffset (.vreg 0 .int) 176)
    { alignedNotrap with readonly := true }

private def chainTail : MInst :=
  .load .uload32 (.vreg 4 .int) (.unsignedOffset (.vreg 3 .int) 0) alignedNotrap

private def chainBlocks : List BLow :=
  [{ start := 0
     sl := [⟨default, [[.vreg 3 .int]], { (default : LState) with emitted := #[chainHead] }⟩,
       ⟨default, [[.vreg 4 .int]], { (default : LState) with emitted := #[chainTail] }⟩]
     data := default
     targets := []
     tst := default
     tst' := { (default : LState) with emitted := #[.rets []] }
     tl := none }]

private def chainRaw : VCode :=
  { name := deadChain.name
    blocks := #[{ label := 0, insts := #[args, chainHead, chainTail, .rets []] }]
    classes := Array.replicate 5 .int
    slotBytes := 0
    outgoing := 0
    rulesFired := #[] }

private def chainDrop : Nat → Nat → Bool :=
  skipAtUsing true deadChain fun b j => b == 0 && j < 2

private def chainMask : Nat → List Bool := skipMask deadChain id chainBlocks chainRaw chainDrop

example :
    SkipHyp deadChain chainRaw id chainBlocks chainDrop (deleteWith chainRaw chainMask) true ∧
      (deleteWith chainRaw chainMask).blocks.map VBlock.insts = #[justReturn] := by
  refine ⟨⟨rfl, by decide +kernel, ?_⟩, by decide +kernel⟩
  intro b j B stm hd hB hs
  simp only [chainDrop, skipAtUsing, hB, hs, Bool.and_eq_true] at hd
  exact hd.2

private def byteState : Clif.State :=
  { frame := { func := deadUload8
               regs := Clif.Regs.empty.set 0 ⟨.i64, 0⟩
               slots := []
               body := deadUload8.blocks[0]!.body
               term := .ret [] }
    callers := []
    mem := { allocs := [⟨0, 1, false⟩], bytes := fun _ => some 42 } }

example :
    ∃ s', Clif.step .empty { funcs := [] } byteState = .next s' ∧ s'.mem = byteState.mem :=
  ⟨{ byteState with frame := { byteState.frame with
    body := [], regs := byteState.frame.regs.set 1 ⟨.i32, 42⟩ } }, rfl, rfl⟩

example :
    Clif.step .empty { funcs := [] } { byteState with mem := {} } =
      .stuck "`notrap` access out of bounds at 0" := rfl

end Backend.Proof.Driver
