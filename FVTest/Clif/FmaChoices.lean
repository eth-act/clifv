import FV.Clif.RunFma

namespace ClifTest.FmaChoices

open Clif

private def mulAdd : Stmt := ⟨[3], .float .fma .f32 [0, 1, 2]⟩
private def readBits : Stmt := ⟨[4], .bitcast .i32 {} 3⟩
private def fn : Function where
  name := "observe"
  sig := { params := List.replicate 3 { ty := .f32 }, returns := [{ ty := .f32 }, { ty := .i32 }] }
  blocks := [{ id := 0, params := [(0, .f32), (1, .f32), (2, .f32)],
               body := [mulAdd, readBits], term := .ret [3, 4] }]

private def prog : Program := { funcs := [fn] }
private def args : List Val := [⟨.f32, 0x7FC00000#32⟩, ⟨.f32, 0x3F800000#32⟩, ⟨.f32, 0#32⟩]
private def entry : State :=
  { frame := { func := fn, slots := [], body := [mulAdd, readBits], term := .ret [3, 4]
               regs := ((Regs.empty.set 0 args[0]).set 1 args[1]).set 2 args[2] }
    callers := [], mem := .empty }

/-- Both the direct return and the bitcast observe the same chosen bits. -/
private theorem chooseAndObserve (r : BitVec 32)
    (h : FSem.FmaResult .b32 0x7FC00000#32 0x3F800000#32 0#32 r) :
    RunFma {} prog "observe" args 3 (.returned [⟨.f32, r⟩, ⟨.i32, r⟩] .empty) := by
  change RunLoopFma {} prog 3 entry _
  refine .next (fuel := 2) (StepFma.scalar_next (ty := .f32) (dst := 3) (rest := [readBits])
    (x := 0) (y := 1) (z := 2) rfl rfl h) ?_
  exact runLoopFma_of_runLoop {} prog 2 _

example : RunFma {} prog "observe" args 3
    (.returned [⟨.f32, 0xFFC00000#32⟩, ⟨.i32, 0xFFC00000#32⟩] .empty) :=
  chooseAndObserve _ (.inr ⟨rfl, rfl⟩)

example : run {} prog "observe" args 3 =
    .returned [⟨.f32, 0x7FC00000#32⟩, ⟨.i32, 0x7FC00000#32⟩] .empty := rfl

end ClifTest.FmaChoices
