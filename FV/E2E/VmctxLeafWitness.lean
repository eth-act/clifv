import FV.E2E.VmctxLeafFinal
import FV.Backend.InputScope
import FV.Backend.LinearScan

/-! The two leaves from stock `runtests/global_value.clif`. -/
namespace E2E.VmctxLeafWitness
open Clif Clif.VmctxLeaf Backend

private def abi : Signature := {
  params := [{ ty := .i64, purpose := .vmctx }], returns := [{ ty := .i64 }] }

private def simple : Function := {
  name := "simple", sig := abi, globals := [(0, .vmctx)]
  blocks := [{ id := 0, params := [(0, .i64)], term := .ret [0] }] }

private def flags : MemFlags := { trapCode := none, aligned := true }

private def loadAdd : Function := {
  name := "load_at_0_and_add", sig := abi
  globals := [(0, .vmctx), (1, .load .i64 flags 0 0)]
  blocks := [{ id := 0, params := [(0, .i64)], term := .ret [2]
               body := [⟨[1], .load .load .i64 flags 0 0⟩, ⟨[3], .iconst .i64 1⟩,
                 ⟨[2], .binary .iadd .i64 1 3⟩] }] }

private theorem simple_checked : normalize? simple = some (normalize simple) := by decide +kernel
private theorem loadAdd_checked : normalize? loadAdd = some (normalize loadAdd) := by decide +kernel

example : !verifiable simple && verifiable (normalize simple) := by decide +kernel
example : !verifiable loadAdd && verifiable (normalize loadAdd) := by decide +kernel
example : locsOf (normalize simple).sig = [.reg (.x 0)] := rfl

-- Do not discard declarations a body could reference, or apply this leaf proof to a caller.
example : normalize? { simple with blocks := [
    { id := 0, params := [(0, .i64)], body := [⟨[1], .symbolValue .i64 0⟩], term := .ret [1] }] } =
      none := by decide +kernel
example : normalize? { simple with blocks := [
    { id := 0, params := [(0, .i64)], body := [⟨[1], .call 0 [0]⟩], term := .ret [1] }] } =
      none := by decide +kernel

private def src (f : Function) (b : Block) (v : Val) (mem : Clif.Mem) : State :=
  { frame := { func := f, regs := Regs.empty.set 0 v, slots := [], body := b.body, term := b.term }
    callers := [], mem }

example :
    let s := src simple simple.blocks[0]! ⟨.i64, 10⟩ .empty
    runLoop .empty ⟨[], [], []⟩ 1 (withFunction s (normalize simple)) =
      .returned [⟨.i64, 10⟩] .empty := by
  dsimp only
  rw [runLoop_eq_of_check simple_checked _ _ _ (src simple simple.blocks[0]! ⟨.i64, 10⟩ .empty)
    rfl ⟨_, rfl, rfl, rfl⟩] <;> rfl

private def heap : Clif.Mem := { allocs := [⟨4096, 8, false⟩], bytes := fun _ => some 0 }

example :
    let s := src loadAdd loadAdd.blocks[0]! ⟨.i64, 4096⟩ heap
    runLoop .empty ⟨[], [], []⟩ 4 (withFunction s (normalize loadAdd)) = .returned [⟨.i64, 1⟩] heap := by
  dsimp only
  rw [runLoop_eq_of_check loadAdd_checked _ _ _ (src loadAdd loadAdd.blocks[0]! ⟨.i64, 4096⟩ heap)
    rfl ⟨_, rfl, rfl, rfl⟩] <;> rfl

-- Exercise the actual successful artifact path required by `backend_correct_vmctx_leaf`.
-- The register allocation need not be the reference allocator's.
private def checkedArtifact (f : Function) (words : Nat) : Bool :=
  let result : Except String Bool := do
    let some g := normalize? f | return false
    let vc ← lowerFunction g
    if !verifiable g || !Proof.Driver.lowerCheck g vc then return false
    let vcp ← prepareChecked (cleanupStage g vc)
    let rf ← leanAlloc vcp
    checkAlloc vcp rf
    let af ← lowerRFunc vcp rf
    let af := frameless false vcp af
    let fa ← emitFunc 0 af
    let fb ← fa.layout
    pure (!af.frame && fa.leafChk && regArgsB g.sig && Proof.formsCoveredB ⟨fa.k, af.slotBase⟩ vcp &&
      fb.words.size == words && fb.relocs.isEmpty && fb.traps.isEmpty)
  result.toOption.getD false

#guard checkedArtifact simple 1
#guard checkedArtifact loadAdd 3

end E2E.VmctxLeafWitness
