import FV.E2E.HalfwordPlan
import FV.E2E.I128Cmp
import FV.Backend.Proof.RefinesInsts2

namespace E2E.HalfwordPlan
open Backend Backend.Proof
open I128Cmp (Gpr rn Keeps)
set_option autoImplicit false

private def gpr (n : Nat) : Option Gpr := if h : n < 19 then some ⟨n, h⟩ else none
private def rx (r : Gpr) : Reg := .x r.val
private def xr (s : Arm.ArmState) (r : Gpr) : BitVec 64 := Arm.r (.GPR (rn r)) s
private def indexExt (signed : Bool) : ExtendOp := if signed then .sxtw else .uxtw
private def halfOp (signed : Bool) : LoadOp := if signed then .sload16 else .uload16
private def mark : Option Clif.TrapCode := some .heapOob

private inductive Addr where
  | unsigned (base : Gpr) (off : Nat) (scaled : off % 2 = 0) (fits : off / 2 < 4096)
  | unscaled (base : Gpr) (off : Int) (lo : -256 ≤ off) (hi : off < 256)
  | indexed (base index : Gpr) (signed : Bool)

private def Addr.mode : Addr → AMode
  | .unsigned base off .. => .unsignedOffset (rx base) off
  | .unscaled base off .. => .unscaled (rx base) off
  | .indexed base index signed => .regExtended (rx base) (rx index) (indexExt signed)

private def parseAddr : AMode → Option Addr
  | .unsignedOffset (.x b) off => do
    let r ← gpr b
    if h : off % 2 = 0 ∧ off / 2 < 4096 then some (.unsigned r off h.1 h.2) else none
  | .unscaled (.x b) off => do
    let r ← gpr b
    if h : -256 ≤ off ∧ off < 256 then some (.unscaled r off h.1 h.2) else none
  | .regExtended (.x b) (.x i) .uxtw => return .indexed (← gpr b) (← gpr i) false
  | .regExtended (.x b) (.x i) .sxtw => return .indexed (← gpr b) (← gpr i) true
  | _ => none

private inductive Op where
  | index (dst base index : Gpr) (signed : Bool)
  | load (dst : Gpr) (signed : Bool) (addr : Addr)
  | sxth (dst src : Gpr)
  | add (dst lhs rhs : Gpr) (extendRhs : Bool)

private def Op.insn : Op → Insn
  | .index d b i sg => .aluRRRExtend .add true (rx d) (rx b) (rx i) (indexExt sg)
  | .load d sg a => .load (halfOp sg) (rx d) a.mode
  | .sxth d r => .bfm .sBfm false (rx d) (rx r) 0 15
  | .add d a b false => .aluRRR .add false (rx d) (rx a) (rx b)
  | .add d a b true => .aluRRRExtend .add false (rx d) (rx a) (rx b) .sxth

private def Op.trap : Op → Option Clif.TrapCode
  | .load .. => mark
  | _ => none

private def Op.line (o : Op) : Line := .ins o.insn o.trap

private def parseOp : Line → Option Op
  | .ins (.aluRRRExtend .add true (.x d) (.x b) (.x i) .uxtw) none =>
    return .index (← gpr d) (← gpr b) (← gpr i) false
  | .ins (.aluRRRExtend .add true (.x d) (.x b) (.x i) .sxtw) none =>
    return .index (← gpr d) (← gpr b) (← gpr i) true
  | .ins (.load .uload16 (.x d) a) (some .heapOob) => return .load (← gpr d) false (← parseAddr a)
  | .ins (.load .sload16 (.x d) a) (some .heapOob) => return .load (← gpr d) true (← parseAddr a)
  | .ins (.bfm .sBfm false (.x d) (.x r) 0 15) none => return .sxth (← gpr d) (← gpr r)
  | .ins (.aluRRR .add false (.x d) (.x a) (.x b)) none => return .add (← gpr d) (← gpr a) (← gpr b) false
  | .ins (.aluRRRExtend .add false (.x d) (.x a) (.x b) .sxth) none =>
    return .add (← gpr d) (← gpr a) (← gpr b) true
  | _ => none

/-- Unsigned loads carry a full zero-extended halfword. Signed loads and arithmetic
carry only the low 32 bits; an X-result signed load need not zero its high bits. -/
private inductive Sym where
  | unknown | base | index | indexed
  | raw (i : Nat)
  | sum (e : Sum)
  deriving DecidableEq

private structure Scan where
  regs : Gpr → Sym
  next : Nat

private def start : Scan := ⟨fun r => if r = 0 then .base else if r = 1 then .index else .unknown, 0⟩
private def Scan.set (st : Scan) (r : Gpr) (v : Sym) (advance : Nat := 0) : Scan :=
  ⟨fun i => if i = r then v else st.regs i, st.next + advance⟩
private def loadSym (signed : Bool) (i : Nat) : Sym := if signed then .sum (.read i) else .raw i

private inductive CheckAddr (p : Plan) (st : Scan) : Addr → Int → Prop where
  | unsigned {b off hs hf} (h : st.regs b = .indexed) : CheckAddr p st (.unsigned b off hs hf) off
  | unscaled {b off lo hi} (h : st.regs b = .indexed) : CheckAddr p st (.unscaled b off lo hi) off
  | indexed {b i sg} (hb : st.regs b = .base) (hi : st.regs i = .index) (he : sg = p.signedIndex) :
      CheckAddr p st (.indexed b i sg) 0

private def checkAddr (p : Plan) (st : Scan) (a : Addr) : Option {off // CheckAddr p st a off} :=
  match a with
  | .unsigned b off .. => if h : st.regs b = .indexed then some ⟨off, .unsigned h⟩ else none
  | .unscaled b off .. => if h : st.regs b = .indexed then some ⟨off, .unscaled h⟩ else none
  | .indexed b i sg =>
    if h : st.regs b = .base ∧ st.regs i = .index ∧ sg = p.signedIndex then
      some ⟨0, .indexed h.1 h.2.1 h.2.2⟩
    else none

private inductive Visit (p : Plan) (st : Scan) : Op → Scan → Prop where
  | index {d b i sg} (hb : st.regs b = .base) (hi : st.regs i = .index) (he : sg = p.signedIndex) :
      Visit p st (.index d b i sg) (st.set d .indexed)
  | load {d sg a off} (ha : CheckAddr p st a off) (ho : p.offsets[st.next]? = some off) :
      Visit p st (.load d sg a) (st.set d (loadSym sg st.next) 1)
  | sxth {d r i} (hr : st.regs r = .raw i) : Visit p st (.sxth d r) (st.set d (.sum (.read i)))
  | add {d a b x y} (ha : st.regs a = .sum x) (hb : st.regs b = .sum y) :
      Visit p st (.add d a b false) (st.set d (.sum (.add x y)))
  | addExt {d a b x i} (ha : st.regs a = .sum x) (hb : st.regs b = .raw i) :
      Visit p st (.add d a b true) (st.set d (.sum (.add x (.read i))))

private def visit (p : Plan) (st : Scan) (o : Op) : Option {t // Visit p st o t} :=
  match o with
  | .index d b i sg =>
    if h : st.regs b = .base ∧ st.regs i = .index ∧ sg = p.signedIndex then
      some ⟨st.set d .indexed, .index h.1 h.2.1 h.2.2⟩
    else none
  | .load d sg a => do
    let ⟨off, ha⟩ ← checkAddr p st a
    if ho : p.offsets[st.next]? = some off then
      some ⟨st.set d (loadSym sg st.next) 1, .load ha ho⟩
    else none
  | .sxth d r =>
    match h : st.regs r with
    | .raw i => some ⟨st.set d (.sum (.read i)), .sxth h⟩
    | _ => none
  | .add d a b false =>
    match ha : st.regs a, hb : st.regs b with
    | .sum x, .sum y => some ⟨st.set d (.sum (.add x y)), .add ha hb⟩
    | _, _ => none
  | .add d a b true =>
    match ha : st.regs a, hb : st.regs b with
    | .sum x, .raw i => some ⟨st.set d (.sum (.add x (.read i))), .addExt ha hb⟩
    | _, _ => none

private inductive Checked (p : Plan) : Scan → List Op → Scan → Prop where
  | nil (st : Scan) : Checked p st [] st
  | cons {st mid last o os} : Visit p st o mid → Checked p mid os last → Checked p st (o :: os) last

private def scan (p : Plan) (st : Scan) (ops : List Op) : Option {last // Checked p st ops last} :=
  match ops with
  | [] => some ⟨st, .nil st⟩
  | o :: os => do
    let ⟨mid, ho⟩ ← visit p st o
    let ⟨last, ht⟩ ← scan p mid os
    return ⟨last, .cons ho ht⟩

private def traps (ops : List Op) : List TrapSite :=
  ops.zipIdx.filterMap fun (o, k) => o.trap.map fun tr => ⟨4 * k, tr⟩

/-- The checked instruction stream, relocation-free layout, ordered load sites and symbolic result. -/
structure Machine (p : Plan) (fa : FnAsm) where
  bin : FnBin
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  result : Sum
  private label : Lbl
  private ops : List Op
  private last : Scan
  private lines : fa.lines.toList = .label label :: (ops.map Op.line ++ [.ins .ret])
  private sites : bin.traps = traps ops
  private checked : Checked p start ops last
  private readCount : last.next = p.offsets.length
  private returns : last.regs 0 = .sum result

def checkMachine (p : Plan) (fa : FnAsm) : Option (Machine p fa) := do
  let .label l :: rest := fa.lines.toList | none
  let ops ← rest.dropLast.mapM parseOp
  let ⟨last, checked⟩ ← scan p start ops
  let .sum result := last.regs 0 | none
  if ht : fa.lines.toList = .label l :: (ops.map Op.line ++ [.ins .ret]) ∧
      last.next = p.offsets.length ∧ last.regs 0 = .sum result then
    match he : fa.layout with
    | .ok b =>
      if hb : b.relocs = [] ∧ b.traps = traps ops then
        some ⟨b, he, hb.1, result, l, ops, last, ht.1, hb.2, checked, ht.2.1, ht.2.2⟩
      else none
    | .error _ => none
  else none

private def readAddr (p : Plan) (s : Arm.ArmState) (off : Int) : BitVec 64 :=
  p.address (xreg 0 s) ((xreg 1 s).setWidth 32) off

private def values (p : Plan) (s : Arm.ArmState) : List (BitVec 16) :=
  p.offsets.map fun off => Arm.read_mem_bytes 2 (readAddr p s off) s

private def Sym.holds (p : Plan) (s : Arm.ArmState) (v : BitVec 64) : Sym → Prop
  | .unknown => True
  | .base => v = xreg 0 s
  | .index => v = xreg 1 s
  | .indexed => v = readAddr p s 0
  | .raw i => v = ((values p s)[i]?.getD 0).setWidth 64
  | .sum e => v.setWidth 32 = e.eval (values p s)

private def Agree (p : Plan) (s : Arm.ArmState) (st : Scan) (u : Arm.ArmState) : Prop :=
  Keeps s u ∧ ∀ r, (st.regs r).holds p s (xr u r)

private theorem agreeStart (p : Plan) (s : Arm.ArmState) : Agree p s start s := by
  refine ⟨⟨rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  intro r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  simp [start, h0, h1, Sym.holds]

private def write (s : Arm.ArmState) (d : Gpr) (v : BitVec 64) : Arm.ArmState :=
  Arm.w .PC (Arm.r .PC s + 4#64) (Arm.w (.GPR (rn d)) v s)

private theorem writeOne {e : Env} {i : Insn} {tr : Option Clif.TrapCode} {a : Arm.ArmInst}
    {s : Arm.ArmState} {d : Gpr} {v : BitVec 64} (ha : i.toArmInst e = .ok a)
    (he : Arm.exec_inst a s = write s d v) : StepsOk e [.ins i tr] s (write s d v) := by
  rw [← he]
  refine steps_cons ha ?_ ?_ (Arm.ProgKeep.exec_inst_program _ _) rfl <;>
    simp [he, write, Arm.r_of_w_same, Arm.r_of_w_different]

private theorem agreeWrite {p : Plan} {s u : Arm.ArmState} {st : Scan} (h : Agree p s st u)
    (d : Gpr) {v : BitVec 64} {sym : Sym} (hv : sym.holds p s v) (a : Nat) :
    Agree p s (st.set d sym a) (write u d v) := by
  refine ⟨h.1.trans ⟨by simp [write, Arm.ArmState.mem_w_eq_mem], ?_⟩, ?_⟩
  · intro f hp _ hr
    have hd : f ≠ .GPR (rn d) := fun eq => hr ⟨d, eq⟩
    simp [write, Arm.r_of_w_different hp, Arm.r_of_w_different hd]
  · intro r
    by_cases hr : r = d
    · subst r; simpa [Scan.set, xr, write, Arm.r_of_w_different, Arm.r_of_w_same] using hv
    have hnum : rn r ≠ rn d := rnum_ne (by have := r.isLt; omega) (by have := d.isLt; omega)
      (fun eq => hr (Fin.ext eq))
    simpa [Scan.set, hr, xr, write, Arm.r_of_w_different, hnum] using h.2 r

private theorem encZR (r : Gpr) : (rx r).encZR = .ok (rn r) := by
  have h := r.isLt
  simp [rx, rn, Reg.encZR, show r.val ≤ 30 by omega, pure, Except.pure]

private theorem encSP (r : Gpr) : (rx r).encSP = .ok (rn r) := encZR r

private theorem rnNe31 (r : Gpr) : rn r ≠ 31#5 := rnum_ne31 (by have := r.isLt; omega)

private theorem extendHalf (x : BitVec 32) :
    Arm.extend_reg x (Arm.decode_reg_extend ExtendOp.sxth.bits) 0 = (x.setWidth 16).signExtend 32 := by
  change (BitVec.signExtend 32 (BitVec.extractLsb' 0 16 x)) <<< (0 : Nat) = _
  rw [BitVec.shiftLeft_zero]
  congr 1

private theorem extendIndex (signed : Bool) (x : BitVec 64) :
    Arm.extend_reg x (Arm.decode_reg_extend (indexExt signed).bits) 0 =
      if signed then (x.setWidth 32).signExtend 64 else (x.setWidth 32).zeroExtend 64 := by
  cases signed <;>
    simp [indexExt, ExtendOp.bits, Arm.decode_reg_extend, Arm.extend_reg, Arm.ExtendType.unsigned_len] <;> rfl

private theorem stepsExtended (env : Env) (s : Arm.ArmState) (wide : Bool) (d a b : Gpr) (e : ExtendOp) :
    StepsOk env [.ins (.aluRRRExtend .add wide (rx d) (rx a) (rx b) e)] s
      (write s d (if wide then xr s a + Arm.extend_reg (xr s b) (Arm.decode_reg_extend e.bits) 0
        else (((xr s a).setWidth 32) + Arm.extend_reg ((xr s b).setWidth 32)
          (Arm.decode_reg_extend e.bits) 0).setWidth 64)) := by
  let j : Arm.Add_sub_ext_reg_cls :=
    { sf := b1 wide, op := 0, S := 0, opt := 0, Rm := rn b, option := e.bits, imm3 := 0,
      Rn := rn a, Rd := rn d }
  apply writeOne (a := .DPR (.Add_sub_ext_reg j))
  · simp [Insn.toArmInst, Insn.armFields, j, ALUOp.addSub?, encZR, encSP, bind, Except.bind, pure, Except.pure] <;> rfl
  · cases wide <;> simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_add_sub_ext_reg, j,
      Arm.read_gpr_zr, rnNe31, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc,
      xr, write, b1, Arm.fst_AddWithCarry_eq_add,
      Arm.w_of_w_commute (fld1 := .GPR (rn d)) (fld2 := .PC) (by simp)]

private theorem stepsAdd (env : Env) (s : Arm.ArmState) (d a b : Gpr) :
    StepsOk env [.ins ((Op.add d a b false).insn)] s
      (write s d (((xr s a).setWidth 32 + (xr s b).setWidth 32).setWidth 64)) := by
  let j : Arm.Add_sub_shifted_reg_cls :=
    { sf := 0, op := 0, S := 0, shift := 0, imm6 := 0, Rm := rn b, Rn := rn a, Rd := rn d }
  apply writeOne (a := .DPR (.Add_sub_shifted_reg j))
  · simp [Op.insn, Insn.toArmInst, Insn.armFields, j, ALUOp.addSub?, encZR, bind, Except.bind, pure, Except.pure] <;> rfl
  · have shift0 (x : BitVec 32) : Arm.shift_reg x (Arm.decode_shift 0#2) 0#6 = x := BitVec.shiftLeft_zero x
    simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, j, shift0,
      Arm.read_gpr_zr, rnNe31, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc,
      xr, write, Arm.fst_AddWithCarry_eq_add,
      Arm.w_of_w_commute (fld1 := .GPR (rn d)) (fld2 := .PC) (by simp)]

private theorem stepsSxth (env : Env) (s : Arm.ArmState) (d a : Gpr) :
    StepsOk env [(.sxth d a : Op).line] s
      (write s d ((((xr s a).setWidth 16).signExtend 32).setWidth 64)) := by
  let j : Arm.Bitfield_cls := { sf := 0, opc := 0, N := 0, immr := 0, imms := 15, Rn := rn a, Rd := rn d }
  apply writeOne (a := .DPI (.Bitfield j))
  · simp [Op.insn, Insn.toArmInst, Insn.armFields, j, encZR, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPI.exec_bitfield j s = _
    refine (exec_bfm32 0#2 (.inl rfl) 0 15 (by decide) (by decide) (rn a) (rn d) s).trans ?_
    simp [bfmVal, Arm.read_gpr_zr, rnNe31, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr,
      Arm.read_pc, Arm.write_pc, xr, write, Arm.r_of_w_different, BitVec.setWidth_setWidth_of_le]

private theorem addrSound {p : Plan} {st : Scan} {s u : Arm.ArmState} {a : Addr} {off : Int}
    (ha : CheckAddr p st a off) (h : Agree p s st u) : a.mode.addr ⟨0, 0⟩ 2 u = readAddr p s off := by
  cases ha with
  | @unsigned b off _ _ he =>
    have hv := h.2 b
    rw [he] at hv
    change xr u b = readAddr p s 0 at hv
    change xr u b + BitVec.ofNat 64 off = readAddr p s (Int.ofNat off)
    simp [hv, readAddr, Plan.address, BitVec.ofInt_natCast]
  | @unscaled b off _ _ he =>
    have hv := h.2 b
    rw [he] at hv
    change xr u b = readAddr p s 0 at hv
    change xr u b + BitVec.ofInt 64 off = readAddr p s off
    simp [hv, readAddr, Plan.address]
  | @indexed b i sg hb hi he =>
    have hvb := h.2 b
    have hvi := h.2 i
    rw [hb] at hvb
    rw [hi] at hvi
    change xr u b + Arm.extend_reg (xr u i) (Arm.decode_reg_extend (indexExt sg).bits) 0 = readAddr p s 0
    simp only [Sym.holds] at hvb hvi
    simp [hvb, hvi, readAddr, Plan.address, extendIndex, he]

private theorem Addr.final (a : Addr) : FinalAM 2 a.mode := by
  cases a with
  | unsigned b off hs hf => exact ⟨by have := b.isLt; change b.val ≤ 30; omega, hs, hf⟩
  | unscaled b off lo hi => exact ⟨by have := b.isLt; change b.val ≤ 30; omega, lo, hi⟩
  | indexed b i sg =>
    refine ⟨by have := b.isLt; change b.val ≤ 30; omega,
      by have := i.isLt; change i.val ≤ 30; omega, ?_⟩
    cases sg <;> simp [indexExt]

private theorem Addr.notSp (a : Addr) : a.mode.base ≠ .sp := by cases a <;> simp [Addr.mode, AMode.base, rx]

private theorem memValue {p : Plan} {s u : Arm.ArmState} {st : Scan} {it : Int}
    (h : Agree p s st u) (ho : p.offsets[st.next]? = some it) :
    Arm.read_mem_bytes 2 (readAddr p s it) u = ((values p s)[st.next]?.getD 0) := by
  rw [read_mem_bytes_congr 2 _ (fun a _ => congrFun h.1.1 _)]
  simp [values, List.getElem?_map, ho]

private theorem halfReadLo (v : BitVec 16) : (v.signExtend 64).setWidth 32 = v.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem visitSound {p : Plan} {st next : Scan} {o : Op} (hv : Visit p st o next)
    (env : Env) {s u : Arm.ArmState} (h : Agree p s st u) :
    ∃ v, StepsOk env [o.line] u v ∧ Agree p s next v := by
  cases hv with
  | @index d b i sg hb hi he =>
    have hvb := h.2 b
    have hvi := h.2 i
    rw [hb] at hvb
    rw [hi] at hvi
    refine ⟨_, stepsExtended env u true d b i (indexExt sg), agreeWrite h d ?_ 0⟩
    simp only [Sym.holds] at hvb hvi
    simp [Sym.holds, readAddr, Plan.address, extendIndex, he, hvb, hvi]
  | @load d sg a off ha ho =>
    have hb : (halfOp sg).bytes = 2 := by cases sg <;> rfl
    obtain ⟨ai, he, hex⟩ := exec_load_line env ⟨0, 0⟩ (halfOp sg)
      (by cases sg <;> decide) d.val (by have := d.isLt; omega) a.mode (hb ▸ a.final) u
      (fun hs => (a.notSp hs).elim)
    have hx : Arm.exec_inst ai u = write u d (ldX (halfOp sg) (readAddr p s off) u) := by
      simpa [hb, addrSound ha h, write, rn] using hex
    refine ⟨_, writeOne he hx, agreeWrite h d ?_ 1⟩
    cases sg <;> simp [loadSym, halfOp, Sym.holds, ldX, memValue h ho, halfReadLo, Sum.eval]
  | @sxth d r i hr =>
    have he := h.2 r
    rw [hr] at he
    refine ⟨_, stepsSxth env u d r, agreeWrite h d ?_ 0⟩
    simp [Sym.holds] at he
    simp [Sym.holds, Sum.eval, he, BitVec.setWidth_setWidth_of_le]
  | @add d a b x y ha hb =>
    have hxa := h.2 a
    have hxb := h.2 b
    rw [ha] at hxa
    rw [hb] at hxb
    refine ⟨_, stepsAdd env u d a b, agreeWrite h d ?_ 0⟩
    simp only [Sym.holds] at hxa hxb
    simp [Sym.holds, Sum.eval, BitVec.setWidth_setWidth_of_le, hxa, hxb]
  | @addExt d a b x i ha hb =>
    have hxa := h.2 a
    have hxb := h.2 b
    rw [ha] at hxa
    rw [hb] at hxb
    refine ⟨_, stepsExtended env u false d a b .sxth, agreeWrite h d ?_ 0⟩
    simp [Sym.holds] at hxa hxb
    simp [Sym.holds, Sum.eval, extendHalf, hxa, hxb, BitVec.setWidth_setWidth_of_le]

private theorem checkedSound {p : Plan} {st next : Scan} {ops : List Op} (hc : Checked p st ops next)
    (env : Env) {s u : Arm.ArmState} (h : Agree p s st u) :
    ∃ v, StepsOk env (ops.map Op.line) u v ∧ Agree p s next v := by
  induction hc generalizing env u with
  | nil => exact ⟨u, rfl, h⟩
  | cons ho _ ih =>
    obtain ⟨w, hw, hmid⟩ := visitSound ho env h
    obtain ⟨v, hv, hlast⟩ := ih { env with pc := env.pc + 4 } hmid
    exact ⟨v, StepsOk.append hw hv, hlast⟩

private theorem Op.unhooked (o : Op) : o.insn.hooked = false := by
  cases o with
  | add _ _ _ b => cases b <;> rfl
  | _ => rfl

/-- A normal execution of the accepted binary returns the checked i32 sum, preserving
memory, the program, and the callee-saved state. The read sites are checked in execution
order; this theorem makes no assumption about their contents or the upper bits of X1. -/
theorem Machine.run {p : Plan} {fa : FnAsm} (q : Machine p fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry q.bin base ra s) :
    ∃ n, let t := runX (ArmStepX X H fa) n s
      ArmRet ra s t ∧ t.mem = s.mem ∧ t.program = s.program ∧
        (xreg 0 t).setWidth 32 = q.result.eval (p.offsets.map fun off =>
          Arm.read_mem_bytes 2 (p.address (xreg 0 s) ((xreg 1 s).setWidth 32) off) s) := by
  refine ⟨(q.ops.map Op.line).length + 1, I128Cmp.leaf_run (X := X) (H := H)
    (labels := []) (good := fun t => (xreg 0 t).setWidth 32 = q.result.eval (values p s))
    q.layout (by simpa using q.lines) entry ?_ ?_ ?_⟩
  · intro l hl
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨o.insn, o.trap, rfl, o.unhooked⟩
  · intro env
    obtain ⟨t, hs, h⟩ := checkedSound q.checked env (agreeStart p s)
    have hr := h.2 0
    rw [q.returns] at hr
    exact ⟨t, hs, h.1, hr⟩
  · intro t ht
    simpa [xreg, Arm.r_of_w_different] using ht

end E2E.HalfwordPlan
