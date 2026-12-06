import FV.Backend.Proof.StockAddSubExtensionWitnessAddRightUnsigned
import FV.Backend.Proof.StockAddSubExtensionWitnessAddRightSigned
import FV.Backend.Proof.StockAddSubExtensionWitnessAddLeftUnsigned
import FV.Backend.Proof.StockAddSubExtensionWitnessAddLeftSigned
import FV.Backend.Proof.StockAddSubExtensionWitnessSubRightUnsigned
import FV.Backend.Proof.StockAddSubExtensionWitnessSubRightSigned

namespace Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
private theorem scope (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) : LowerScope (function kind ty src signed) :=
  lowerScope_of (by cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel)
private theorem observed (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) : observedReport kind ty src signed = some true := by
  cases kind <;> cases signed
  · exact observedAddRightUnsigned ty src supported
  · exact observedAddRightSigned ty src supported
  · exact observedAddLeftUnsigned ty src supported
  · exact observedAddLeftSigned ty src supported
  · exact observedSubRightUnsigned ty src supported
  · exact observedSubRightSigned ty src supported

private theorem dfg_base (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) : DFGCons (built kind ty src signed).1 (frame kind ty src signed) := by
  constructor
  · intro x j info cl v defined found original pure lookup
    by_cases param : x = 7 ∨ x = 31
    · rcases param with rfl | rfl
      · have absent : (built kind ty src signed).1.defInst? 7 = none := by cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
        rw [absent] at defined; cases defined
      · have absent : (built kind ty src signed).1.defInst? 31 = none := by cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
        rw [absent] at defined; cases defined
    · by_cases extended : x = 63
      · subst x
        cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        all_goals
          change some 0 = some j at defined
          cases defined
          obtain ⟨bound,equal⟩ := Array.getElem?_eq_some_iff.mp found
          subst info; cases original; cases lookup
          exact ⟨[_],fun cm => rfl,rfl⟩
      · simp only [not_or] at param
        simp [frame,param.1,param.2,extended] at lookup
  · intro x t v typed lookup
    by_cases present : x = 7 ∨ x = 31 ∨ x = 63
    · rcases present with rfl | rfl | rfl <;> cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals change some (.int _) = some t at typed
      all_goals cases typed; cases lookup; rfl
    · simp only [not_or] at present
      simp [frame,present.1,present.2.1,present.2.2] at lookup
private theorem dfg_transport {a b : Ctx} {fr : Clif.Frame}
    (insts : a.insts.map sourceKey = b.insts.map sourceKey)
    (types : a.valTy = b.valTy) (defs : a.valDef = b.valDef) (dfg : DFGCons b fr) : DFGCons a fr := by
  constructor
  · intro x j info cl v defined found original pure lookup
    have view : (b.insts[j]?).map sourceKey = some (sourceKey info) := by
      rw [← Array.getElem?_map,← insts,Array.getElem?_map,found]; rfl
    obtain ⟨info',found',same⟩ := Option.map_eq_some_iff.mp view
    have clifEq := congrArg Prod.fst same
    have resultsEq := congrArg Prod.snd same
    change info'.clif = info.clif at clifEq
    change info'.results = info.results at resultsEq
    obtain ⟨vals,evaluated,written⟩ := dfg.1 x j info' cl v
      (by simpa only [Ctx.defInst?,defs] using defined) found' (clifEq.trans original) pure lookup
    exact ⟨vals,evaluated,by rw [← resultsEq]; exact written⟩
  · simpa only [FrameTyped,Ctx.valueType?,types] using dfg.2
private structure Inputs (kind : Kind) (ty src : Clif.Ty) (signed : Bool) where
  result : Result
  event : BlockScanEvent
  record : ScanRecord
  info : IInfo
  step : Step
  run : Stock.lower (function kind ty src signed) = .ok result
  events : event ∈ result.blockScans.toList
  records : record ∈ event.output.records
  current : record.inst = 1
  source : event.ctx.insts[record.inst]? = some info
  clif : info.clif = some (instruction kind ty src signed)
  results : info.results = [100]
  mapped : event.ctx.valueReg? 100 = some (.vreg 195 .int)
  recorded : record.output.step = some step
  emitted : step.decision = .emitted
  selectedId : step.rules.getLast? = some kind.rule.id
  outputs : step.results = [[.vreg 196 .int]]
  frontier : record.input.base.nextVreg = 196
  dfg : DFGCons event.ctx (frame kind ty src signed)
  held : ValuesHeld (Demanded record.output.state) event.ctx (frame kind ty src signed) (fun k => regs ty src (aliasNum result.final.alias k))
private theorem inputs (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) : Nonempty (Inputs kind ty src signed) := by
  have actual := observed kind ty src signed supported
  unfold observedReport at actual
  cases run : Stock.lower (function kind ty src signed) with
  | error err => simp only [run,Except.toOption,Option.map_none] at actual; cases actual
  | ok result =>
    rw [run] at actual
    simp only [Except.toOption,Option.map_some,Option.some.injEq,Bool.and_eq_true,
      decide_eq_true_eq,List.any_eq_true,beq_iff_eq,and_assoc] at actual
    obtain ⟨alias192,alias193,event,events,ctxEq,record,records,current,demandEq,frontier,stepData⟩ := actual
    simp only [ctxKey,Prod.mk.injEq] at ctxEq
    obtain ⟨insts,types,defs,maps⟩ := ctxEq
    obtain ⟨step,recorded,emitted,selectedId,outputs⟩ := (by
      simpa only [Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using stepData :
        ∃ step,record.output.step = some step ∧ step.decision = .emitted ∧ step.rules.getLast? = some kind.rule.id ∧
          step.results = [[.vreg 196 .int]])
    have keyAt : (event.ctx.insts[record.inst]?).map sourceKey = some (some (instruction kind ty src signed),[100]) := by
      rw [← Array.getElem?_map,insts,current]
      cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    obtain ⟨info,source,keyEq⟩ := Option.map_eq_some_iff.mp keyAt
    have clif := congrArg Prod.fst keyEq
    have results := congrArg Prod.snd keyEq
    change info.clif = some (instruction kind ty src signed) at clif
    change info.results = [100] at results
    have mapped : event.ctx.valueReg? 100 = some (.vreg 195 .int) := by
      simp only [Ctx.valueReg?,maps]
      cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
    have held : ValuesHeld (Demanded record.output.state) event.ctx (frame kind ty src signed)
        (fun k => regs ty src (aliasNum result.final.alias k)) := by
      intro x needed val lookup
      by_cases param : x = 7 ∨ x = 31
      · rcases param with rfl | rfl
        · change some (.ofInt ty 7) = some val at lookup
          cases lookup
          refine ⟨192,?_,?_⟩
          · simp only [Ctx.valueReg?,maps]
            cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
          · dsimp only; rw [alias192]
            cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold VHolds <;> decide +kernel
        · change some (.ofInt src (-5)) = some val at lookup
          cases lookup
          refine ⟨193,?_,?_⟩
          · simp only [Ctx.valueReg?,maps]
            cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
          · dsimp only; rw [alias193]
            cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold VHolds <;> decide +kernel
      · by_cases fused : x = 63
        · subst x
          all_goals
            unfold Demanded at needed
            rw [demandEq] at needed
            change (0 : Nat) ≠ 0 at needed
            exact (needed rfl).elim
        · simp only [not_or] at param
          simp [frame,param.1,param.2,fused] at lookup
    have dfg := dfg_transport insts types defs (dfg_base kind ty src signed supported)
    exact ⟨⟨result,event,record,info,step,run,events,records,current,source,clif,results,mapped,
      recorded,emitted,selectedId,outputs,frontier,dfg,held⟩⟩
private theorem dominated (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) : Dominated (function kind ty src signed) := by
  constructor
  · change ([7,31,63,100] : List Nat).Nodup; decide +kernel
  · intro ctx ranges st build bi b block
    cases bi with
    | zero =>
      simp [function] at block
      subst b
      constructor
      · intro j stm statement v member
        cases j
        · simp at statement; subst stm
          change v ∈ [31] at member
          have equal := List.mem_singleton.mp member
          subst v; simp [availOf,function,defsBefore,defsFrom]
        · rename_i j
          cases j <;> simp at statement
          subst stm; cases kind
          all_goals change v ∈ [_,_] at member
          all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Kind.left,Bool.false_eq_true,ite_false,ite_true] at member
          all_goals rcases member with rfl | rfl <;> simp [availOf,function,defsBefore,defsFrom]
      · intro v member
        have narrowed : v ∈ [100] := by cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact member
        have equal := List.mem_singleton.mp narrowed
        subst v; simp [availOf,function,defsBefore,defsFrom]
    | succ bi => simp [function] at block
  · intro ctx ranges st build tl x available notLocal y member
    have bound := (inFix_fixOk (f := function kind ty src signed) (ctx := ctx) (gn := id)).cand tl x available
    have length : (function kind ty src signed).blocks.length = 1 := rfl
    omega
private theorem frame_available (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (ctx : Ctx) :
    (restrict (frame kind ty src signed) (availOf (function kind ty src signed) (availIn (function kind ty src signed) ctx) 0 1)).regs = (frame kind ty src signed).regs := by
  funext x
  by_cases present : x = 7 ∨ x = 31 ∨ x = 63
  · rcases present with rfl | rfl | rfl <;> apply restrict_regs_of_mem <;> simp [availOf,function,defsBefore,defsFrom]
  · simp only [not_or] at present
    simp [restrict,frame,present.1,present.2.1,present.2.2]
/-- All signed/unsigned extended add/subtract roots at all six legal width pairs have
actual complete original source/record witnesses. The looked-through extended result register
is absent and the held operand has dirty upper bits. -/
theorem stock_lower_addsub_extension_source_witness (kind : Kind) (ty src : Clif.Ty) (signed : Bool) (supported : Supported ty src) :
    ∃ (result : Result) (event : BlockScanEvent) (record : ScanRecord) (step : Step) (ρ' : Nat → CV) (fr' : Clif.Frame),
      Stock.lower (function kind ty src signed) = .ok result ∧ LowerScope (function kind ty src signed) ∧ Dominated (function kind ty src signed) ∧
      event ∈ result.blockScans.toList ∧ record ∈ event.output.records ∧
      record.output.step = some step ∧ step.decision = .emitted ∧ step.rules.getLast? = some kind.rule.id ∧
      step.results = [[.vreg 196 .int]] ∧ record.input.base.nextVreg = 196 ∧
      PRun (fun _ => True) ispec (record.output.emitted.toList.map (·.mapRegs
        (Backend.lowerFunction.resolve result.final.alias (result.final.alias.size+1)))) (regs ty src) ρ' ∧
      VHolds ⟨ty,Clif.Sem.binary kind.cop ((if kind.left then extendedBits ty src signed else BitVec.ofInt ty.width 7))
        ((if kind.left then BitVec.ofInt ty.width 7 else extendedBits ty src signed))⟩ (ρ' 196) ∧
      SourceInstResult Clif.Env.empty {funcs := []} event.ctx record.inst (frame kind ty src signed,Clif.Mem.empty) (fr',Clif.Mem.empty) ∧
      ValuesHeld (fun v => Demanded record.input v ∧
        v ∈ availOf (function kind ty src signed) (availIn (function kind ty src signed) result.ctx) 0 2) event.ctx fr'
        (fun k => ρ' (aliasNum result.final.alias k)) ∧ regs ty src 194 = 0 := by
  obtain ⟨input⟩ := inputs kind ty src signed supported
  have sameFrame := frame_available kind ty src signed input.result.ctx
  have guarded := input.held.mono (fun v (h : Demanded input.record.output.state v ∧
      v ∈ availOf (function kind ty src signed) (availIn (function kind ty src signed) input.result.ctx) 0 1) => h.1)
  let u := (if kind.left then extendedBits ty src signed else BitVec.ofInt ty.width 7)
  let v := (if kind.left then BitVec.ofInt ty.width 7 else extendedBits ty src signed)
  let val : Clif.Val := ⟨ty,Clif.Sem.binary kind.cop u v⟩
  let fr' : Clif.Frame := {frame kind ty src signed with regs := (frame kind ty src signed).regs.set 100 val,body := []}
  have evaluated : instOutcome Clif.Env.empty {funcs := []} (frame kind ty src signed) Clif.Mem.empty (instruction kind ty src signed) =
      .ok ([val],Clif.Mem.empty) := by cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have sourceStep : SourceInstResult Clif.Env.empty {funcs := []} input.event.ctx input.record.inst
      (frame kind ty src signed,Clif.Mem.empty) (fr',Clif.Mem.empty) :=
    ⟨input.info,instruction kind ty src signed,[val],(frame kind ty src signed).regs.set 100 val,[],input.source,input.clif,
      by rw [input.results]; rfl,evaluated,by rw [input.results]; rfl,rfl⟩
  have block : (function kind ty src signed).blocks[0]? = some ((function kind ty src signed).blocks[0]!) := rfl
  have statement : ((function kind ty src signed).blocks[0]!).body[1]? = some (⟨[100],instruction kind ty src signed⟩ : Clif.Stmt) := rfl
  have current : input.record.inst = blockStart (function kind ty src signed) 0 + 1 := by
    simpa only [blockStart,List.take_zero,List.map_nil,List.sum_nil,Nat.zero_add] using input.current
  have restrictedDFG := dfgCons_congr (ctx := input.event.ctx) (fr := frame kind ty src signed)
    (fr' := restrict (frame kind ty src signed) (availOf (function kind ty src signed) (availIn (function kind ty src signed) input.result.ctx) 0 1)) rfl rfl sameFrame input.dfg
  have self : Refines (fun _ => True) ispec := fun _ _ _ _ w' _ h => ⟨w',h,SameWorld.refl _ _⟩
  have clif : input.info.clif = some (.binary (if kind.subtract then .isub else .iadd) ty
      (if kind.left then 63 else 7) (if kind.left then 7 else 63)) := input.clif
  obtain ⟨actualX,actualY,ρ',foundX,foundY,execution,value,memEq,kept,post⟩ := stock_lower_addsub_source_by_instruction
    input.run (scope kind ty src signed supported) (dominated kind ty src signed supported) input.events input.records block statement current
    kind.subtract input.source clif input.results rfl input.mapped input.recorded input.emitted self restrictedDFG guarded sourceStep
  have originalX : (frame kind ty src signed).getAs (if kind.left then 63 else 7) ty = .ok u := by
    cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have originalY : (frame kind ty src signed).getAs (if kind.left then 7 else 63) ty = .ok v := by
    cases kind <;> cases signed <;> rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have getX := (getAs_congr (fr := frame kind ty src signed) (x := if kind.left then 63 else 7) (ty := ty)
    (congrFun sameFrame _)).trans originalX
  have getY := (getAs_congr (fr := frame kind ty src signed) (x := if kind.left then 7 else 63) (ty := ty)
    (congrFun sameFrame _)).trans originalY
  have sameX := Clif.Res.ok.inj (foundX.symm.trans getX)
  have sameY := Clif.Res.ok.inj (foundY.symm.trans getY)
  subst actualX; subst actualY
  rw [input.frontier] at value
  exact ⟨input.result,input.event,input.record,input.step,ρ',fr',input.run,scope kind ty src signed supported,dominated kind ty src signed supported,
    input.events,input.records,input.recorded,input.emitted,input.selectedId,input.outputs,input.frontier,execution,value,sourceStep,post,rfl⟩
end Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
