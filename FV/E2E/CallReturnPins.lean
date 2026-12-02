import FV.E2E.LinkWorld

namespace E2E
open Backend Backend.Proof Backend.Proof.Driver
set_option autoImplicit false
set_option Elab.async false

/-- Caller definitions and callee return pins agree on their common prefix. -/
def CallReturnPins (definitions : List (Reg × Nat)) (pins : List Reg) : Prop :=
  (definitions.map (·.1)).take pins.length = pins.take definitions.length

/-- The previous x0-order call condition retains its exact meaning. -/
theorem CallReturnPins.ordinary {definitions : List (Reg × Nat)} {count : Nat}
    (ordered : (definitions.map (·.1)).take count =
      (List.range (min count definitions.length)).map Reg.x) :
    CallReturnPins definitions ((List.range count).map Reg.x) := by
  simpa only [CallReturnPins,List.length_map,List.length_range,← List.map_take,List.take_range,Nat.min_comm]
    using ordered

/-- Agreement with the callee's return pins gives agreement with any prefix of them (#587: the
call results are the first `sig.returns.length` pins). -/
theorem CallReturnPins.take {definitions : List (Reg × Nat)} {pins : List Reg}
    (matched : CallReturnPins definitions pins) (n : Nat) :
    CallReturnPins definitions (pins.take n) := by
  have prefixed := congrArg (List.take n) matched
  rw [List.take_take,List.take_take] at prefixed
  rw [CallReturnPins,List.length_take,List.take_take,prefixed,Nat.min_comm]

/-- Agreement of a call's first `n` definitions with the callee's return pins is agreement of all
its definitions with the first `n` pins (#1003: a call's results are its first
`sig.returns.length` definitions; the definitions after them are a `try_call`'s exception payload
registers, which no return pin of the callee describes). -/
theorem CallReturnPins.take_defs {definitions : List (Reg × Nat)} {pins : List Reg} {n : Nat} :
    CallReturnPins (definitions.take n) pins ↔ CallReturnPins definitions (pins.take n) := by
  simp only [CallReturnPins,List.map_take,List.take_take,List.length_take,Nat.min_comm]

/-- The first `n` definitions of a call, as register pairs. -/
theorem callDefs_take (definitions : List (Reg × Nat)) (n : Nat) :
    (callDefs definitions).take n = callDefs (definitions.take n) := by
  simp only [callDefs,List.map_take]

/-- When the caller declares exactly the source results, matched physical
pins transfer the callee's result prefix to every caller definition. -/
theorem CallReturnPins.allHold_defs {definitions : List (Reg × Nat)} {pins : List Reg}
    {vals : List Clif.Val} {s : Arm.ArmState}
    (matched : CallReturnPins definitions pins) (hlen : definitions.length = vals.length)
    (hvals : PrefixHold vals (pins.map (regVal s))) :
    AllHold vals (definitions.map fun d => regVal s d.1) := by
  have hle : definitions.length ≤ pins.length := by
    simpa only [hlen, List.length_map] using hvals.1
  have hmatch : definitions.map (·.1) = pins.take definitions.length := by
    unfold CallReturnPins at matched
    rwa [List.take_of_length_le (by simpa only [List.length_map] using hle)] at matched
  have hreads : (definitions.map fun d => regVal s d.1) =
      (pins.map (regVal s)).take definitions.length := by
    rw [← List.map_take, ← hmatch, List.map_map]
    rfl
  apply PrefixHold.allHold
  · rw [hreads]
    exact hvals.take (Nat.le_of_eq hlen.symm)
  · simp [hlen]

/-- Equal return values agree in every actual return pin, including x8. -/
theorem ActRet.pins_agree {ra ra' : BitVec 64} {F G F' G' : BitVec 64 → Prop}
    {us : List (Reg × Reg)} {outs : List CV} {w s t w' s' t' : Arm.ArmState}
    (first : ActRet ra F G us outs w s t) (second : ActRet ra' F' G' us outs w' s' t')
    (arity : us.length = outs.length) :
    ∀ pin ∈ us.map (·.2),regVal t pin = regVal t' pin := by
  intro pin member
  obtain ⟨pair,present,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp present
  have inside : j < outs.length := by rw [← arity]; exact lt_of_getElem? found
  have value : outs[j]? = some outs[j] := List.getElem?_eq_getElem inside
  rw [first.regs j pair.1 pair.2 _ found value,second.regs j pair.1 pair.2 _ found value]

/-- The actual return-pin relation supplies every declared physical call result. -/
theorem CallReturnPins.defRegs {definitions : List (Reg × Nat)} {pins : List Reg}
    (matched : CallReturnPins definitions pins) {ops : Array Operand} {regs : Array Reg}
    (allocated : ((ops.zip regs).toList.filter (·.1.isDef)) =
      (callDefOps definitions).zip (definitions.map (·.1)))
    {actual reference : Arm.ArmState}
    (same : ∀ pin ∈ pins,regVal actual pin = regVal reference pin) :
    ∀ pair ∈ defRegs ops regs (pins.map (regVal reference)),
      regVal actual pair.1.2 = pair.2 := by
  intro pair member
  obtain ⟨⟨op,pin⟩,value⟩ := pair
  rw [Backend.Proof.defRegs,allocated] at member
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
  simp only [List.getElem?_zip_eq_some] at found
  obtain ⟨⟨_,defined⟩,returned⟩ := found
  have pinBound : j < pins.length := by
    have bound := lt_of_getElem? returned
    simpa only [List.length_map] using bound
  have defBound : j < definitions.length := by
    have bound := lt_of_getElem? defined
    simpa only [List.length_map] using bound
  have selected : ((definitions.map (·.1)).take pins.length)[j]? =
      (definitions.map (·.1))[j]? := by
    rw [List.getElem?_take]
    simp only [pinBound,ite_true]
  have returnedPin : pins[j]? = some pin := by
    rw [← selected,matched] at defined
    simpa only [List.getElem?_take,defBound,ite_true] using defined
  have valueEq : regVal reference pin = value := by
    simpa only [List.getElem?_map,returnedPin,Option.map_some,Option.some.injEq] using returned
  rw [← valueEq]
  exact same pin (List.mem_of_getElem? returnedPin)

end E2E
