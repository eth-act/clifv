import FV.E2E.I128AmodesLeaf

namespace E2E.I128Amodes

open Backend

private def source (loadOff storeOff : Int) (loaded stored : Nat) : Option Clif.Function := do
  let [p] := (Clif.parseFile ("function %access_demo(i64) -> i128 {\nblock0(v0: i64):\n" ++
    s!"  v{loaded} = load.i128 v0{loadOff}\n  store.i128 v{stored}, v0{storeOff}\n  return v{loaded}\n" ++ "}\n")).funcs | none
  p.func.toOption

private def artifact (loadOff storeOff : Int) (r hi : Nat)
    (trap : Option Clif.TrapCode := some .heapOob) : FnAsm :=
  { name := "access_demo", k := 7, size := 16,
    lines := #[.label (.block 0), .ins (.mov true (.x r) (.x 0)),
      .ins (.ldp (.x 0) (.x hi) (.unscaled (.x r) loadOff)) trap,
      .ins (.stp (.x 0) (.x 1) (.unscaled (.x r) storeOff)) (some .heapOob), .ins .ret],
    traps := [⟨4, .heapOob⟩, ⟨8, .heapOob⟩] }

private def admitted (loadOff storeOff : Int) (r hi : Nat) (trap : Option Clif.TrapCode) : Bool :=
  (source (-512) (-512) 1 1).any fun f => (check f (artifact loadOff storeOff r hi trap)).isSome

#guard admitted (-512) (-512) 5 1 (some .heapOob)
#guard !admitted (-504) (-504) 5 1 (some .heapOob)
#guard !admitted (-512) (-504) 5 1 (some .heapOob)
#guard !admitted (-512) (-512) 0 1 (some .heapOob)
#guard !admitted (-512) (-512) 5 0 (some .heapOob)
#guard !admitted (-512) (-512) 5 1 none
#guard (source (-512) (-504) 1 1).any fun f => (checkSource f).isNone
#guard (source (-512) (-512) 1 0).any fun f => (checkSource f).isNone

private def x : BitVec 128 := 0x12345678abcdef00a5b6c7d8e9fa0b1c
private def init := Clif.Mem.empty.alloc 16 16
private def pointer : BitVec 64 := BitVec.ofNat 64 (init.1 + 512)
private def sourceRun (m : Clif.Mem) : Option Clif.Outcome := do
  let f ← source (-512) (-512) 1 1
  let p : Clif.Program := { funcs := [f] }
  match Clif.initState p f.name [⟨.i64, pointer⟩] m with
  | .ok s => some (Clif.runLoop .empty p 3 s)
  | _ => none

#guard match sourceRun (init.2.writeBits false init.1 16 x) with
  | some (.returned values m) => values == [⟨.i128, x⟩] && m.readBits false init.1 16 128 == some x
  | _ => false
#guard match sourceRun Clif.Mem.empty with
  | some (.trapped .heapOob) => true
  | _ => false

private def machineRun (mp : ArmFault.MemMap) (fuel : Nat) : Option Arm.ArmState := do
  let fa := artifact (-512) (-512) 5 1
  let b ← fa.layout.toOption
  let s := Arm.set_program Arm.ArmState.default (b.program 0x4000#64)
  let s := Arm.w .PC 0x4000#64 (Arm.w (.GPR 0#5) pointer (Arm.w (.GPR 30#5) 0x8000#64 s))
  let s := Arm.write_mem_bytes 16 (BitVec.ofNat 64 init.1) x s
  pure (ArmFault.runF mp fuel s)

#guard match machineRun ArmFault.MemMap.all 4 with
  | some s => Arm.r .PC s == 0x8000#64 && (Arm.r (.GPR 1#5) s ++ Arm.r (.GPR 0#5) s) == x &&
      Arm.read_mem_bytes 16 (BitVec.ofNat 64 init.1) s == x
  | none => false

-- A fault in only the second half stops at LDP, before either return register is written.
#guard match machineRun (fun a => if a == BitVec.ofNat 64 (init.1 + 15) then .none else .rw) 2 with
  | some s => Arm.r .PC s == 0x4004#64 && Arm.r (.GPR 0#5) s == pointer &&
      Arm.r (.GPR 1#5) s == 0#64 && Arm.r .ERR s == ArmFault.memFault
  | none => false

end E2E.I128Amodes
