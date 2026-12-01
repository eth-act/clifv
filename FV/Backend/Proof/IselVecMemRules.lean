import FV.Backend.Proof.IselFloatMem
import FV.Backend.Proof.IselVecMemArm
import FV.Backend.Proof.IselVecMemPayload

namespace Backend.Proof
open Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000

private theorem ctor_temp_writable_reg_q_iff (ctx : Ctx) (st : LState) (v : V) (st' : LState) :
    externCtor ctx T.temp_writable_reg [.ty (.vec 64 2 true)] st = .ok (v, st') ↔
      v = .reg (st.fresh .float).1 ∧ st' = (st.fresh .float).2 := by
  change ExtResult.ok (.reg (st.fresh .float).1, (st.fresh .float).2) = .ok (v, st') ↔ _
  simp [eq_comm]

private theorem q_load_term : termOf program 539 = pure T.aarch64_fpuload128 := rfl
private theorem q_load_kind : T.aarch64_fpuload128.kind =
    .decl ⟨false, false, false, false⟩ (some .internal) none := rfl
private theorem q_load_rules : program.rulesOf 539 = [rule_inst_3644] := rfl
private theorem q_load_ctor : termOf program 1881 = pure T.«MInst.FpuLoad128» := rfl
private theorem q_load_ctor_kind : T.«MInst.FpuLoad128».kind = .enumVariant 63 := rfl

/-- The pinned 128-bit load helper allocates a SIMD temporary and emits the Q load. -/
theorem fpuload128_helper_ok (ctx : Ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {n : Nat} (hn : 40 ≤ n) {amv flv : V} {s s' : LState × Array RuleId} {v : V}
    (h : ApplyInternal program (sem ctx) cfg n 27 539 [amv, flv] s v s') :
    ∃ m, MInst.ofV (.data tyMInst VIdx.MInst.FpuLoad128 [.reg (s.1.fresh .float).1, amv, flv]) = some m ∧
      v = .reg (s.1.fresh .float).1 ∧ s'.1 = (s.1.fresh .float).2.emit m := by
  obtain ⟨st, tr⟩ := s
  have hp := data_program
  obtain ⟨_, _, _, hL, _, _, _, _, _, _, _, hm, he, rfl, rfl⟩ :=
    internal_split_first hc q_load_term q_load_kind rfl (by rw [q_load_rules]; simp; omega) h
  rw [q_load_rules] at hL
  isel_rule_cases hL
  mem_inv hp [ctor_temp_writable_reg_q_iff, q_load_ctor, q_load_ctor_kind] at hm he
  first | exact ⟨_, ‹_›, rfl, rfl⟩ | exact ⟨_, ‹_›, rfl⟩ | exact ⟨_, ‹_›⟩

private theorem q_store_term : termOf program 548 = pure T.aarch64_fpustore128 := rfl
private theorem q_store_kind : T.aarch64_fpustore128.kind =
    .decl ⟨false, false, false, false⟩ (some .internal) none := rfl
private theorem q_store_rules : program.rulesOf 548 = [rule_inst_3692] := rfl
private theorem q_store_ctor : termOf program 1882 = pure T.«MInst.FpuStore128» := rfl
private theorem q_store_ctor_kind : T.«MInst.FpuStore128».kind = .enumVariant 64 := rfl

/-- The pinned 128-bit store helper returns the Q store as a side effect. -/
theorem fpustore128_helper_ok (ctx : Ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {n : Nat} (hn : 40 ≤ n) {amv flv r : V} {s s' : LState × Array RuleId} {v : V}
    (h : ApplyInternal program (sem ctx) cfg n 46 548 [amv, flv, r] s v s') :
    v = .data 46 0 [.data tyMInst VIdx.MInst.FpuStore128 [r, amv, flv]] ∧ s'.1 = s.1 := by
  obtain ⟨st, tr⟩ := s
  have hp := data_program
  obtain ⟨_, _, _, hL, _, _, _, _, _, _, _, hm, he, rfl, rfl⟩ :=
    internal_split_first hc q_store_term q_store_kind rfl (by rw [q_store_rules]; simp; omega) h
  rw [q_store_rules] at hL
  isel_rule_cases hL
  mem_inv hp [q_store_ctor, q_store_ctor_kind] at hm he

/-- Compose the emitted address, pinned Q load helper, and output register with the
source load contract. -/
theorem qload_root_finish {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR) (hQ : QLoadRefines Rd F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR) {cfg : Config}
    (hco : cfg.checkOverlap = false) {n1 n2 n3 : Nat}
    (hn1 : 300 ≤ n1) (hn2 : 40 ≤ n2) (hn3 : 20 ≤ n3)
    {st st' : LState} {tr tr' : Array RuleId} (hvb : ValsBelow ctx st)
    {ty : Clif.Ty} {fl : Clif.MemFlags} {x : Nat} {off : Int} {results : List Nat}
    (hbt : ty.bytes = 16) (hfl : fl.endianness ≠ some .big)
    (hp64 : ctx.valueType? x = some (.int 64)) (hx : IntPos ctx x)
    {t : CTy} (htb : t.bytes = 16) {amv r out : V} {s2 s3 : LState × Array RuleId}
    (hA : ApplyInternal program (sem ctx) cfg n1 89 574 [.ty t, .value x, .int off]
      (st, tr) amv s2)
    (hH : ApplyInternal program (sem ctx) cfg n2 27 539 [amv, .op (.memFlags fl)] s2 r s3)
    (hO : ApplyInternal program (sem ctx) cfg n3 25 172 [r] s3 out (st', tr')) :
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧ ∃ rss, out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx (.load .load ty fl x off) results st rss st' ms := by
  obtain ⟨ms, am, ham, hok⟩ :=
    amode_bound_okT data_program ctx hco hR hctx hn1 hx hvb (by rw [htb]; decide) hA (sb := sb)
  obtain ⟨mi, hmi, rfl, hs3⟩ := fpuload128_helper_ok ctx hco hn2 hH
  rw [ofV_fpuLoad128 ham, Option.some.injEq] at hmi
  subst mi
  obtain ⟨rfl, hs'⟩ := output_reg_inv data_program ctx hco hn3 hO
  simp only at hs'
  rw [hs3] at hs'
  subst st'
  rw [htb] at hok
  refine ⟨_, ?_, _, rfl, qload_lower_ok hMR hQ hctx hMRo hok hbt hfl hp64⟩
  simp [LState.emit, LState.fresh, hok.frag.emitted]

/-- Compose the selected address and pinned Q store helper with the source store contract. -/
theorem qstore_root_finish {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR) (hQ : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR) {cfg : Config}
    (hco : cfg.checkOverlap = false) {n1 n2 n3 : Nat}
    (hn1 : 300 ≤ n1) (hn2 : 40 ≤ n2) (hn3 : 60 ≤ n3)
    {st st' : LState} {tr tr' : Array RuleId} (hvb : ValsBelow ctx st)
    {ty : Clif.Ty} {fl : Clif.MemFlags} {x y : Nat} {off : Int} {results : List Nat}
    (hbt : ty.bytes = 16) (hfl : fl.endianness ≠ some .big)
    (hp64 : ctx.valueType? y = some (.int 64)) (hy : IntPos ctx y)
    (hxr : ctx.valueReg? x = some (.vreg x .float))
    {t : CTy} (htb : t.bytes = 16) {amv sv out : V} {s2 s4 : LState × Array RuleId}
    (hA : ApplyInternal program (sem ctx) cfg n1 89 574 [.ty t, .value y, .int off]
      (st, tr) amv s2)
    (hH : ApplyInternal program (sem ctx) cfg n2 46 548
      [amv, .op (.memFlags fl), .reg (.vreg x .float)] s2 sv s4)
    (hS : ApplyInternal program (sem ctx) cfg n3 25 243 [sv] s4 out (st', tr')) :
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧ ∃ rss, out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx (.store .store ty fl x y off) results st rss st' ms := by
  obtain ⟨ms, am, ham, hok⟩ :=
    amode_bound_okT data_program ctx hco hR hctx hn1 hy hvb (by rw [htb]; decide) hA (sb := sb)
  obtain ⟨rfl, hs4⟩ := fpustore128_helper_ok ctx hco hn2 hH
  obtain ⟨mi, hmi, hs', rfl⟩ := side_effect_inst_ok data_program hco (ctx := ctx) hn3 hS
  rw [ofV_fpuStore128 ham, Option.some.injEq] at hmi
  subst mi
  simp only at hs'
  rw [hs4] at hs'
  subst st'
  rw [htb] at hok
  have hlo := qstore_lower_ok (env := env) (cp := cp) (results := results) hMR hQ hctx hMRo
    hok hbt hfl hp64 (hvb x _ hxr)
  refine ⟨_, ?_, _, rfl, hlo.toR⟩
  simp [LState.emit, hok.frag.emitted]

/-- The enabled data constructor feeds exact address, flags and offset to the pinned Q load. -/
theorem instData_qload (f : Clif.Function) (sh : Clif.VShape) (hs : sh.width = 128)
    (fl : Clif.MemFlags) (hf : fl.endianness ≠ some .big) (p : Nat) (off : Int) :
    instData f (.load .load (.vec sh) fl p off) (allowQMem := true) =
      .ok (instDataV "Load" [opcodeV (loadOpcode .load), .value p, .op (.memFlags fl), .int off]) := by
  cases sh <;> simp_all [instData, Clif.Ty.width, eTy, Clif.Ty.isArithFloat]

/-- The enabled Q store constructor keeps both source operands in Cranelift order. -/
theorem instData_qstore (f : Clif.Function) (sh : Clif.VShape) (hs : sh.width = 128)
    (fl : Clif.MemFlags) (hf : fl.endianness ≠ some .big) (x p : Nat) (off : Int) :
    instData f (.store .store (.vec sh) fl x p off) (allowQMem := true) =
      .ok (instDataV "Store" [opcodeV (storeOpcode .store), .values [x, p], .op (.memFlags fl), .int off]) := by
  cases sh <;> simp_all [instData, Clif.Ty.width, eTy, Clif.Ty.isArithFloat]

private theorem q_ty128_term : termOf program 117 = pure T.ty_128 := rfl
private theorem q_ty128_kind : T.ty_128.kind =
    .decl ⟨false, false, false, false⟩ none (some (.external "ty_128" false)) := rfl

set_option maxHeartbeats 800000 in
/-- The pinned `load_ty_vec128` root refines an original fixed-width CLIF vector load. -/
theorem load_q_root_ok {p : Program} (hp : Data p) (hpin : Nonempty (p = program))
    {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR) (hQ : QLoadRefines Rd F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR)
    {ii : Nat} {info : IInfo} (hi : ctx.insts[ii]? = some info)
    {sh : Clif.VShape} (hs : sh.width = 128) {fl : Clif.MemFlags} (hf : fl.endianness ≠ some .big)
    {x : Nat} {off : Int} (hic : info.clif = some (.load .load (.vec sh) fl x off))
    {cfg : Config} (hco : cfg.checkOverlap = false)
    {m n : Nat} (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    {st st' : LState} {tr tr' : Array RuleId} (hvb : ValsBelow ctx st)
    {env' : Interp.Env V} {s1 : LState × Array RuleId} {out : V}
    (hmatch : (matchRule p (sem ctx) cfg m rule_lower_2633 [.inst ii]).run (st, tr) =
      .ok (some env', s1))
    (heval : (evalExpr p (sem ctx) cfg n rule_lower_2633.rhs env').run s1 =
      .ok (some out, (st', tr'))) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx (.load .load (.vec sh) fl x off) info.results st rss st' ms := by
  have hwidth : termOf p 117 = pure T.ty_128 := Classical.choice hpin ▸ q_ty128_term
  have hterm : termOf p 539 = pure T.aarch64_fpuload128 := Classical.choice hpin ▸ q_load_term
  have hA64 := hctx.addr64 _ _ _ _ hi hic rfl
  have hIP := hctx.intOps _ _ _ hi hic x (by simp [intArgs])
  have hdata := hctx.data _ _ _ hi hic
  rw [instData_qload f sh hs fl hf] at hdata
  change Except.ok (V.data 152 16 [.data 151 29 [], .value x, .op (.memFlags fl), .int off]) =
    Except.ok info.data at hdata
  simp only [Except.ok.injEq] at hdata
  have hbytes : (Clif.Ty.vec sh).bytes = 16 := by
    simp only [Clif.Ty.bytes, Clif.Ty.width, hs, Nat.reduceDiv]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 100 := ⟨m - 100, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 100 := ⟨n - 100, by omega⟩
  mem_inv hp [hwidth, q_ty128_kind, ext_ty_float_or_vec_iff] at hmatch heval
  simp only [hi, Option.some.injEq] at *
  isel_destruct
  subst_vars
  simp only [← hdata] at *
  repeat (mem_inv_simp [hterm, q_load_kind] at * <;> isel_destruct <;> subst_vars)
  have hA := ‹ApplyInternal _ _ _ _ 89 574 _ _ _ _›
  have hH := ‹ApplyInternal _ _ _ _ 27 539 _ _ _ _›
  have hO := ‹ApplyInternal _ _ _ _ 25 172 _ _ _ _›
  simp only [Classical.choice hpin] at hA hH hO
  obtain ⟨ms, hms, rss, hrss, hok⟩ := qload_root_finish hR hMR hQ hctx hMRo hco
    (n1 := n + 94) (n2 := n + 96) (n3 := n + 98)
    (by omega) (by omega) (by omega) hvb hbytes hf hA64 hIP (t := .float 128) rfl hA hH hO
  exact ⟨ms, hms, rss, hrss, hok⟩

set_option maxHeartbeats 800000 in
/-- The pinned fixed-width Q store root refines the original CLIF store. -/
theorem store_q_root_ok {p : Program} (hp : Data p) (hpin : Nonempty (p = program))
    {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR) (hQ : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR)
    {ii : Nat} {info : IInfo} (hi : ctx.insts[ii]? = some info)
    {sh : Clif.VShape} (hs : sh.width = 128) {fl : Clif.MemFlags} (hf : fl.endianness ≠ some .big)
    {x y : Nat} {off : Int} (hic : info.clif = some (.store .store (.vec sh) fl x y off))
    (hxt : ctx.valueType? x = some (CTy.ofClif (.vec sh)))
    {cfg : Config} (hco : cfg.checkOverlap = false)
    {m n : Nat} (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    {st st' : LState} {tr tr' : Array RuleId} (hvb : ValsBelow ctx st)
    {env' : Interp.Env V} {s1 : LState × Array RuleId} {out : V}
    (hmatch : (matchRule p (sem ctx) cfg m rule_lower_2754 [.inst ii]).run (st, tr) =
      .ok (some env', s1))
    (heval : (evalExpr p (sem ctx) cfg n rule_lower_2754.rhs env').run s1 =
      .ok (some out, (st', tr'))) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx (.store .store (.vec sh) fl x y off) info.results st rss st' ms := by
  have hwidth : termOf p 117 = pure T.ty_128 := Classical.choice hpin ▸ q_ty128_term
  have hterm : termOf p 548 = pure T.aarch64_fpustore128 := Classical.choice hpin ▸ q_store_term
  have hA64 := hctx.addr64 _ _ _ _ hi hic rfl
  have hIP := hctx.intOps _ _ _ hi hic y (by simp)
  have hxr : ctx.valueReg? x = some (.vreg x .float) := by
    have hr := hctx.typedReg _ _ hxt
    cases sh <;> exact hr
  have hdata := hctx.data _ _ _ hi hic
  rw [instData_qstore f sh hs fl hf] at hdata
  change Except.ok (V.data 152 22 [.data 151 30 [], .values [x, y], .op (.memFlags fl), .int off]) =
    Except.ok info.data at hdata
  simp only [Except.ok.injEq] at hdata
  have hbytes : (Clif.Ty.vec sh).bytes = 16 := by
    simp only [Clif.Ty.bytes, Clif.Ty.width, hs, Nat.reduceDiv]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 100 := ⟨m - 100, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 100 := ⟨n - 100, by omega⟩
  mem_inv hp [hwidth, q_ty128_kind, ext_ty_float_or_vec_iff] at hmatch heval
  simp only [hi, Option.some.injEq] at *
  isel_destruct
  subst_vars
  simp only [← hdata] at *
  repeat (mem_inv_simp [hterm, q_store_kind, ctor_put_in_reg_iff] at * <;> isel_destruct <;> subst_vars)
  simp only [hxr, Option.some.injEq] at *
  subst_vars
  have hxr' : ctx.valueReg? x = some (.vreg x .float) := by
    have hr := hctx.typedReg _ _ hxt
    cases sh <;> exact hr
  have hA := ‹ApplyInternal _ _ _ _ 89 574 _ _ _ _›
  have hH := ‹ApplyInternal _ _ _ _ 46 548 _ _ _ _›
  have hS := ‹ApplyInternal _ _ _ _ 25 243 _ _ _ _›
  simp only [Classical.choice hpin] at hA hH hS
  exact qstore_root_finish hR hMR hQ hctx hMRo hco
    (n1 := n + 94) (n2 := n + 96) (n3 := n + 98)
    (by omega) (by omega) (by omega) hvb hbytes hf hA64 hIP hxr' (t := .float 128) rfl hA hH hS

/-- The native fixed-width Q memory rules of the pinned lowering program. -/
def qMemRootRule (r : Rule) : Bool := r.id == 1049 || r.id == 1075

theorem lower_qMemRoot_filter : (program.rulesOf TId.lower).filter qMemRootRule =
    [rule_lower_2633, rule_lower_2754] := by
  rw [program_rulesOf_686]
  rfl

/-- Source-side conditions for dispatching to a checked Q memory root. -/
inductive QMemRootInst (ctx : Ctx) : Rule → Clif.Inst → Prop where
  | load (shape : Clif.VShape) (flags : Clif.MemFlags) (addr : Nat) (off : Int) :
      shape.width = 128 → flags.endianness ≠ some .big →
      QMemRootInst ctx rule_lower_2633 (.load .load (.vec shape) flags addr off)
  | store (shape : Clif.VShape) (flags : Clif.MemFlags) (value addr : Nat) (off : Int) :
      shape.width = 128 → flags.endianness ≠ some .big →
      ctx.valueType? value = some (CTy.ofClif (.vec shape)) →
      QMemRootInst ctx rule_lower_2754 (.store .store (.vec shape) flags value addr off)

/-- Dispatch either pinned Q memory rule without expanding the scalar root domain. -/
theorem qMemRootInst_ok {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR)
    (hL : QLoadRefines Rd F sb isem) (hS : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR)
    {r : Rule} {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : ctx.insts[ii]? = some info) (hic : info.clif = some inst)
    (hscope : QMemRootInst ctx r inst)
    {cfg : Config} (hco : cfg.checkOverlap = false)
    {m n : Nat} (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    {st st' : LState} {tr tr' : Array RuleId} (hvb : ValsBelow ctx st)
    {env' : Interp.Env V} {s1 : LState × Array RuleId} {out : V}
    (hmatch : (matchRule program (sem ctx) cfg m r [.inst ii]).run (st, tr) = .ok (some env', s1))
    (heval : (evalExpr program (sem ctx) cfg n r.rhs env').run s1 = .ok (some out, (st', tr'))) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx inst info.results st rss st' ms := by
  cases hscope with
  | load _ _ _ _ hw hf =>
    exact load_q_root_ok data_program ⟨rfl⟩ hR hMR hL hctx hMRo hi hw hf hic hco hm hn hvb hmatch heval
  | store _ _ _ _ _ hw hf hv =>
    exact store_q_root_ok data_program ⟨rfl⟩ hR hMR hS hctx hMRo hi hw hf hic hv hco hm hn hvb hmatch heval

private def qMemRootIdB (ctx : Ctx) (id : RuleId) : Clif.Inst → Bool
  | .load .load (.vec sh) fl _ _ =>
      id == 1049 && sh.width == 128 && fl.endianness != some .big
  | .store .store (.vec sh) fl value _ _ =>
      id == 1075 && sh.width == 128 && fl.endianness != some .big &&
        decide (ctx.valueType? value = some (CTy.ofClif (.vec sh)))
  | _ => false

/-- Check that a pinned rule receipt corresponds to the original fixed-width Q access. -/
def qMemRootInstB (ctx : Ctx) (r : Rule) (i : Clif.Inst) : Bool := qMemRootIdB ctx r.id i

/-- The last trace entry is the enclosing lowering rule, not a nested helper. -/
def qMemTraceB (ctx : Ctx) (i : Clif.Inst) (tr : List RuleId) : Bool :=
  match tr.getLast? with
  | some id => qMemRootIdB ctx id i
  | none => false

/-- Checking a receipt against the generated rule table and original operands yields
the exact source conditions used by the native memory theorem. -/
theorem qMemRootInstB_sound {ctx : Ctx} {r : Rule} {i : Clif.Inst}
    (hr : r ∈ program.rulesOf TId.lower) (h : qMemRootInstB ctx r i = true) :
    QMemRootInst ctx r i := by
  unfold qMemRootInstB qMemRootIdB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    have hroot : qMemRootRule r = true := by simp [qMemRootRule, h.1.1]
    have hs := List.mem_filter.2 ⟨hr, hroot⟩
    rw [lower_qMemRoot_filter] at hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl
    · exact .load _ _ _ _ h.1.2 h.2
    · cases h.1.1
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    have hroot : qMemRootRule r = true := by simp [qMemRootRule, h.1.1.1]
    have hs := List.mem_filter.2 ⟨hr, hroot⟩
    rw [lower_qMemRoot_filter] at hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl
    · cases h.1.1.1
    · exact .store _ _ _ _ _ h.1.1.2 h.1.2 h.2
  · cases h

/-- A successful interpreter call with a validated Q trace is covered by the
generated rule proof for the original CLIF instruction. -/
theorem qMemTrace_ok {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR)
    (hL : QLoadRefines Rd F sb isem) (hS : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : ctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {cfg : Config} (hco : cfg.checkOverlap = false) {n : Nat}
    (hf : 1002 + (program.rulesOf TId.lower).length ≤ n)
    {st st' : LState} {tr tr' : Array RuleId} {out : V}
    (hvb : ValsBelow ctx st) (hcheck : qMemTraceB ctx inst tr'.toList = true)
    (h : (applyTerm program (sem ctx) cfg (n + 1) 25 TId.lower [.inst ii]).run (st, tr) =
      .ok (some out, (st', tr'))) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx inst info.results st rss st' ms := by
  obtain ⟨r, hr, m, bindings, s1, st1, tr1, hmn, hmatch, heval, heq⟩ :=
    applyTerm_internal_some hco program_term_686 term_686_kind rfl h
  cases heq
  have hroot : qMemRootInstB ctx r inst = true := by
    simpa [qMemTraceB, qMemRootInstB] using hcheck
  change n ≤ m + 2 + (program.rulesOf TId.lower).length at hmn
  exact qMemRootInst_ok hR hMR hL hS hctx hMRo hi hic (qMemRootInstB_sound hr hroot)
    hco (by omega) (by omega) hvb hmatch heval

/-- Check the trace returned by the lowering driver against the actual rule run. -/
theorem qMemRun_ok {F Rd : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function}
    {ctx : Ctx} (hR : Refines F isem) (hMR : MRStable F MR)
    (hL : QLoadRefines Rd F sb isem) (hS : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : ctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {st st' : LState} {tr : List RuleId} {out : V} (hvb : ValsBelow ctx st)
    (hcheck : qMemTraceB ctx inst tr = true)
    (h : runTerm ctx "lower" [.inst ii] st = .ok (some out, st', tr)) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd isem MR env cp ctx inst info.results st rss st' ms := by
  unfold runTerm Interp.run at h
  rw [program_termByName_lower] at h
  dsimp only at h
  cases ha : (applyTerm program (sem ctx) {} 1000000 T.lower.ret T.lower.id [.inst ii]).run
      (st, #[]) with
  | error e => rw [ha] at h; cases h
  | ok result =>
    obtain ⟨v, st2, tr2⟩ := result
    rw [ha] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hlen : 1002 + (program.rulesOf TId.lower).length ≤ 999999 := by
      rw [show TId.lower = 686 from rfl, data_program.r686]
      decide
    exact qMemTrace_ok hR hMR hL hS hctx hMRo hi hic rfl hlen hvb hcheck ha

end Backend.Proof
