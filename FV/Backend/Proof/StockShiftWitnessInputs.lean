import FV.Backend.Proof.StockShiftWitnessInputsLslRegister
import FV.Backend.Proof.StockShiftWitnessInputsLslLiteral
import FV.Backend.Proof.StockShiftWitnessInputsLsrRegister
import FV.Backend.Proof.StockShiftWitnessInputsLsrLiteral
import FV.Backend.Proof.StockShiftWitnessInputsAsrRegister
import FV.Backend.Proof.StockShiftWitnessInputsAsrLiteral

namespace Backend.Stock.Proof.ScalarShift.Witness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
private theorem observed (kind : Kind) (ty : Clif.Ty) (literal : Bool)
    (supported : ty = .i8 ∨ ty = .i16 ∨ ty = .i32 ∨ ty = .i64) :
    observedReport kind ty literal = some true := by
  cases kind <;> cases literal
  · exact observedLslRegister ty supported
  · exact observedLslLiteral ty supported
  · exact observedLsrRegister ty supported
  · exact observedLsrLiteral ty supported
  · exact observedAsrRegister ty supported
  · exact observedAsrLiteral ty supported

structure Inputs (kind : Kind) (ty : Clif.Ty) (literal : Bool) where
  result : Result
  event : BlockScanEvent
  record : ScanRecord
  info : IInfo
  step : Step
  run : Stock.lower (function kind ty literal) = .ok result
  events : event ∈ result.blockScans.toList
  records : record ∈ event.output.records
  current : record.inst = rootIndex literal
  source : event.ctx.insts[record.inst]? = some info
  clif : info.clif = some (instruction kind ty)
  results : info.results = [100]
  mapped : event.ctx.valueReg? 100 = some (.vreg 194 .int)
  recorded : record.output.step = some step
  emitted : step.decision = .emitted
  selectedId : step.rules.getLast? = some (kind.rule (wide ty)).id
  insts : event.ctx.insts.map sourceKey = (built kind ty literal).1.insts.map sourceKey
  types : event.ctx.valTy = (built kind ty literal).1.valTy
  defs : event.ctx.valDef = (built kind ty literal).1.valDef
  held : ValuesHeld (Demanded record.output.state) event.ctx (frame kind ty literal)
    (fun k => regs ty literal (aliasNum result.final.alias k))
theorem inputs (kind : Kind) (ty : Clif.Ty) (literal : Bool)
    (supported : ty = .i8 ∨ ty = .i16 ∨ ty = .i32 ∨ ty = .i64) : Nonempty (Inputs kind ty literal) := by
  have actual := observed kind ty literal supported
  unfold observedReport at actual
  cases run : Stock.lower (function kind ty literal) with
  | error err => simp only [run,Except.toOption,Option.map_none] at actual; cases actual
  | ok result =>
    rw [run] at actual
    simp only [Except.toOption,Option.map_some,Option.some.injEq,Bool.and_eq_true,
      decide_eq_true_eq,List.any_eq_true,beq_iff_eq,and_assoc] at actual
    obtain ⟨alias192,alias193,event,events,ctxEq,record,records,current,demandEq,stepData⟩ := actual
    simp only [ctxKey,Prod.mk.injEq] at ctxEq
    obtain ⟨insts,types,defs,maps⟩ := ctxEq
    obtain ⟨step,recorded,emitted,selectedId⟩ := (by
      simpa only [Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using stepData :
        ∃ step,record.output.step = some step ∧ step.decision = .emitted ∧
          step.rules.getLast? = some (kind.rule (wide ty)).id)
    have keyAt : (event.ctx.insts[record.inst]?).map sourceKey = some (some (instruction kind ty),[100]) := by
      rw [← Array.getElem?_map,insts,current]
      cases kind <;> cases literal <;> rcases supported with rfl | rfl | rfl | rfl <;> decide +kernel
    obtain ⟨info,source,keyEq⟩ := Option.map_eq_some_iff.mp keyAt
    have clif := congrArg Prod.fst keyEq
    have results := congrArg Prod.snd keyEq
    change info.clif = some (instruction kind ty) at clif
    change info.results = [100] at results
    have mapped : event.ctx.valueReg? 100 = some (.vreg 194 .int) := by
      simp only [Ctx.valueReg?,maps]
      cases kind <;> cases literal <;> rcases supported with rfl | rfl | rfl | rfl <;> rfl
    have held : ValuesHeld (Demanded record.output.state) event.ctx (frame kind ty literal)
        (fun n => regs ty literal (aliasNum result.final.alias n)) := by
      intro x needed val lookup
      by_cases seven : x = 7
      · subst x
        change some (.ofInt ty (-91)) = some val at lookup
        cases lookup
        refine ⟨192,?_,?_⟩
        · simp only [Ctx.valueReg?,maps]
          cases kind <;> cases literal <;> rcases supported with rfl | rfl | rfl | rfl <;> rfl
        · dsimp only
          rw [alias192]
          cases literal <;> rcases supported with rfl | rfl | rfl | rfl <;> unfold VHolds <;> decide +kernel
      · by_cases thirtyone : x = 31
        · subst x
          cases literal
          · change some (.ofInt .i64 273) = some val at lookup
            cases lookup
            refine ⟨193,?_,?_⟩
            · simp only [Ctx.valueReg?,maps]
              cases kind <;> rcases supported with rfl | rfl | rfl | rfl <;> rfl
            · dsimp only; rw [alias193]; rcases supported with rfl | rfl | rfl | rfl <;> unfold VHolds <;> decide +kernel
          · have unused : record.output.state.demand[31]! = 0 := by rw [demandEq]; rfl
            exact False.elim (needed unused)
        · simp [frame,seven,thirtyone] at lookup
    exact ⟨⟨result,event,record,info,step,run,events,records,current,source,clif,results,mapped,
      recorded,emitted,selectedId,insts,types,defs,held⟩⟩

end Backend.Stock.Proof.ScalarShift.Witness
