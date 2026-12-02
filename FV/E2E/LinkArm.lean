import FV.E2E.LinkWorld
import FV.E2E.CompiledEither
import FV.E2E.LinkClifN
import FV.E2E.Link
import FV.E2E.PairDriver
import FV.E2E.LinkPlace

/-! # Linking at the Arm level: the program's own callees run their compiled code

`backend_correct_linked` (`FV/E2E/Link.lean`) states a function's Arm code against the
whole-program CLIF run with the program callees' contracts as premises. Here the machine runs
the program callees' compiled code, and their contracts are discharged from their own
per-function theorems (`backend_correct_world`), by induction on the whole-program fuel.

* `linkedCall M a s`: a `bl` of a function compiled as `a` from state `s`, run by the machine
  `M`: the callee's ABI entry (`enterAt`: its program, pc at its base, return address in x30),
  then the state at its first return to `pc + 4` with the entry `sp`, without error (with the
  caller's program again); a callee that never returns gives an error state (`junkAt`).
* `LinkSys.hooks M`: the hooks of the linked machine whose program callees run at most `M`
  levels deep (`hooks (M + 1)` runs a callee `g` of `P` by `ArmStepX _ (hooks M) (A g).fa`);
  calls of externs outside `P` and TLS keep the base hooks.
* `LinkSys.X M`: the external semantics of the VCode run of an activation: a call of a function
  of `P` gives what the linked machine computes from a canonical state built from the call's
  arguments and the caller's world (`LinkSys.canon`), defined when the callee's CLIF run at depth
  `M` returns (`LinkSys.Cond`).
* `LinkSys.crun M`: that CLIF run of a program callee at depth `M`, which the per-function
  environments run program callees by (`envR`, `envOf`: `Clif.linkEnvR`); the induction needs
  `LinkSys.CrunOk` of it. `LinkSys.std`: the whole-program run of at most `M` steps
  (`Clif.linkEnvN`, `backend_correct_program_budget`); `LinkSys.peak F`: the run of fuel `F` with
  at most `M - 1` callers of its own (`Clif.linkEnvD`, `backend_correct_program_peak`: the stack
  of the source run's peak call depth, whatever its length).
-/

namespace E2E

open Backend Backend.Proof Backend.Proof.Driver

/-! ## Machine-state helpers -/

theorem r_set_program (f : Arm.StateField) (s : Arm.ArmState) (p : Arm.Program) :
    Arm.r f (Arm.set_program s p) = Arm.r f s := by
  cases f <;> unfold Arm.r <;> rfl

@[simp] theorem mem_set_program (s : Arm.ArmState) (p : Arm.Program) :
    (Arm.set_program s p).mem = s.mem := rfl

@[simp] theorem program_set_program (s : Arm.ArmState) (p : Arm.Program) :
    (Arm.set_program s p).program = p := rfl

/-- `s` with memory `m`. -/
def setMem (s : Arm.ArmState) (m : Arm.Memory) : Arm.ArmState := { s with mem := m }

theorem r_setMem (f : Arm.StateField) (s : Arm.ArmState) (m : Arm.Memory) :
    Arm.r f (setMem s m) = Arm.r f s := by
  cases f <;> unfold Arm.r <;> rfl

@[simp] theorem mem_setMem (s : Arm.ArmState) (m : Arm.Memory) : (setMem s m).mem = m := rfl

@[simp] theorem program_setMem (s : Arm.ArmState) (m : Arm.Memory) :
    (setMem s m).program = s.program := rfl

theorem runX_add (f : Arm.ArmState → Arm.ArmState) :
    ∀ (a b : Nat) (s : Arm.ArmState), runX f (a + b) s = runX f b (runX f a s)
  | 0, b, s => by simp [runX]
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runX]
    exact runX_add f a b (f s)

/-! ## The linked call -/

/-- The compiled image of one function: the pipeline's artifacts and its load address. -/
structure Art where
  k : Nat
  vc : VCode
  vcp : VCode
  rf : RFunc
  af : AFunc
  fa : FnAsm
  fb : FnBin
  base : BitVec 64

/-- The ABI entry state of the callee `a` for a `bl` at `s`: the callee's program, pc at its
base, the return address (the instruction after the `bl`) in x30. -/
def enterAt (a : Art) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC a.base (Arm.w (.GPR 30#5) (Arm.r .PC s + 4) (Arm.set_program s (a.fb.program a.base)))

/-- The state after a call whose callee does not return: an error, at the next instruction. -/
def junkAt (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .ERR (.Other "linked callee did not return") (Arm.w .PC (Arm.r .PC s + 4) s)

/-- The callee `a`, called at `s`, has returned in `t`: at the return address, with the
caller's `sp`, without error, with its own program. -/
def RetOf (a : Art) (s t : Arm.ArmState) : Prop :=
  Arm.r .PC t = Arm.r .PC s + 4 ∧ Arm.r .ERR t = .None ∧ t.program = a.fb.program a.base ∧
    spv t = spv s

open Classical in
/-- The first `i ≥ k` (searching `fuel` steps) with `p i`. -/
noncomputable def findFrom (p : Nat → Prop) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if p k then k else findFrom p fuel (k + 1)

theorem findFrom_spec (p : Nat → Prop) : ∀ fuel k, (∃ j, k ≤ j ∧ j ≤ k + fuel ∧ p j) →
    p (findFrom p fuel k) ∧ ∀ i, k ≤ i → i < findFrom p fuel k → ¬ p i
  | 0, k, ⟨j, h1, h2, hj⟩ => by
    obtain rfl : j = k := by omega
    exact ⟨hj, fun i h1 h2 => by simp [findFrom] at h2; omega⟩
  | fuel + 1, k, ⟨j, h1, h2, hj⟩ => by
    classical
    by_cases hk : p k
    · simp only [findFrom, if_pos hk]
      exact ⟨hk, fun i h1 h2 => by omega⟩
    · simp only [findFrom, if_neg hk]
      have hjk : j ≠ k := fun e => hk (e ▸ hj)
      obtain ⟨hp, hmin⟩ := findFrom_spec p fuel (k + 1) ⟨j, by omega, by omega, hj⟩
      refine ⟨hp, fun i hi1 hi2 => ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · obtain rfl : i = k := by omega
        exact hk
      · exact hmin i h hi2

/-- The least `n` with `p n`. -/
noncomputable def firstNat (p : Nat → Prop) (h : ∃ n, p n) : Nat :=
  findFrom p (Classical.choose h) 0

theorem firstNat_spec (p : Nat → Prop) (h : ∃ n, p n) :
    p (firstNat p h) ∧ ∀ i < firstNat p h, ¬ p i :=
  have hs := findFrom_spec p (Classical.choose h) 0
    ⟨_, Nat.zero_le _, by omega, Classical.choose_spec h⟩
  ⟨hs.1, fun i hi => hs.2 i (Nat.zero_le _) hi⟩

open Classical in
/-- **A `bl` of the function compiled as `a`, run by the machine `M`**: from the callee's entry
state, the state at its first return (`RetOf`), with the caller's program. -/
noncomputable def linkedCall (M : Arm.ArmState → Arm.ArmState) (a : Art) (s : Arm.ArmState) :
    Arm.ArmState :=
  if h : ∃ n, RetOf a s (runX M n (enterAt a s)) then
    Arm.set_program (runX M (firstNat _ h) (enterAt a s)) s.program
  else junkAt s

theorem wordsAt_find_none {base a : BitVec 64} :
    ∀ {ws : List (BitVec 32)} {k : Nat},
      (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (4 * (k + j))) → (wordsAt base k ws).find? a = none
  | [], _, _ => rfl
  | w :: ws, k, h => by
    simp only [wordsAt, Arm.Map.find?]
    rw [if_neg (fun e => h 0 (by simp) (by rw [← e]; simp))]
    exact wordsAt_find_none fun j hj => by
      have := h (j + 1) (by simp; omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at this

/-- The program of the function `a` has no word at an address outside its code. -/
theorem program_find_none {a : Art} {ra : BitVec 64}
    (hra : ∀ k < a.fb.words.size, ra ≠ a.base + BitVec.ofNat 64 (4 * k)) :
    (a.fb.program a.base).find? ra = none :=
  wordsAt_find_none fun j hj => by simpa using hra j (by simpa using hj)

/-- No instruction of the laid-out function `fa` (laid out as `fb` at `base`) is at an address
outside its code. -/
theorem insnAt_none {fa : FnAsm} {fb : FnBin} {lm : Std.HashMap Lbl Nat} {base pc : BitVec 64}
    (hl : fa.layout = .ok fb) (hm : labelOffsets fa.lines = .ok lm)
    (hra : ∀ k < fb.words.size, pc ≠ base + BitVec.ofNat 64 (4 * k)) :
    insnAt fa base pc = none := by
  unfold insnAt
  rw [dif_neg]
  rintro ⟨j, i, t, hj, he⟩
  obtain ⟨h4, w, -, hw⟩ := FnAsm.layout_word hl hm hj rfl
  have hk := (Array.getElem?_eq_some_iff.mp hw).1
  exact hra _ hk (by rw [← he]; congr 2; omega)

theorem stepi_err {s : Arm.ArmState} (h : Arm.r .ERR s ≠ .None) : Arm.stepi s = s := by
  unfold Arm.stepi
  have h' : Arm.read_err s ≠ .None := h
  revert h'
  cases Arm.read_err s <;> simp

/-- **Past the return address the callee's machine stops with an error**: at a state with the
callee's program, no error and the pc outside the callee's code, the next step of the machine
`ArmStepX X H a.fa` errors, and an error state stays put. -/
theorem retStuck {X : ExtSem} {H : ArmHooks} {a : Art} {lm : Std.HashMap Lbl Nat}
    (hl : a.fa.layout = .ok a.fb) (hm : labelOffsets a.fa.lines = .ok lm)
    {t : Arm.ArmState} (hprog : t.program = a.fb.program a.base)
    (hra : ∀ k < a.fb.words.size, Arm.r .PC t ≠ a.base + BitVec.ofNat 64 (4 * k)) :
    ∀ n, Arm.r .ERR (runX (ArmStepX X H a.fa) (n + 1) t) ≠ .None := by
  have hins : ∀ u : Arm.ArmState, u.program = a.fb.program a.base → Arm.r .PC u = Arm.r .PC t →
      ArmStepX X H a.fa u = Arm.stepi u := by
    intro u hu hpc
    have hnone : insnAt a.fa (progBase u) (Arm.r .PC u) = none := by
      by_cases hw : a.fb.words.toList = []
      · unfold insnAt
        split
        · rename_i h
          obtain ⟨j, i, t', hj, -⟩ := h
          obtain ⟨-, w, -, hw'⟩ := FnAsm.layout_word hl hm hj rfl
          have := (Array.getElem?_eq_some_iff.mp hw').1
          simp only [Array.toList_eq_nil_iff] at hw
          simp [hw] at this
        · rfl
      · rw [progBase_eq (by rw [hu]; rfl) hw, hpc]
        exact insnAt_none hl hm hra
    simp only [ArmStepX, hnone]
  -- one step from an error-free state outside the code: an error
  have h1 : ∀ u : Arm.ArmState, u.program = a.fb.program a.base → Arm.r .PC u = Arm.r .PC t →
      Arm.r .ERR (ArmStepX X H a.fa u) ≠ .None := by
    intro u hu hpc
    rw [hins u hu hpc]
    by_cases he : Arm.r .ERR u = .None
    · unfold Arm.stepi
      simp only [Arm.read_err] at he ⊢
      rw [he]
      simp only
      have hf : Arm.fetch_inst (Arm.read_pc u) u = none := by
        unfold Arm.fetch_inst
        rw [hu]
        simp only [Arm.read_pc] at *
        rw [hpc]
        exact program_find_none hra
      rw [hf]
      simp [Arm.r, Arm.write_err, Arm.read_base_error, Arm.write_base_error]
    · rw [stepi_err he]; exact he
  -- the error state is a fixed point
  have hfix : ∀ u : Arm.ArmState, u.program = a.fb.program a.base → Arm.r .PC u = Arm.r .PC t →
      Arm.r .ERR u ≠ .None → ArmStepX X H a.fa u = u := fun u hu hpc he => by
    rw [hins u hu hpc, stepi_err he]
  have hstep1 : (ArmStepX X H a.fa t).program = a.fb.program a.base ∧
      Arm.r .PC (ArmStepX X H a.fa t) = Arm.r .PC t := by
    rw [hins t hprog rfl]
    by_cases he : Arm.r .ERR t = .None
    · unfold Arm.stepi
      simp only [Arm.read_err] at he ⊢
      rw [he]
      simp only
      have hf : Arm.fetch_inst (Arm.read_pc t) t = none := by
        unfold Arm.fetch_inst
        rw [hprog]
        exact program_find_none hra
      rw [hf]
      simp only [Arm.write_err]
      exact ⟨by rw [Arm.w_program]; exact hprog, Arm.r_of_w_different (by simp)⟩
    · rw [stepi_err he]; exact ⟨hprog, rfl⟩
  have hP : ∀ m, (runX (ArmStepX X H a.fa) (m + 1) t).program = a.fb.program a.base ∧
      Arm.r .PC (runX (ArmStepX X H a.fa) (m + 1) t) = Arm.r .PC t ∧
      Arm.r .ERR (runX (ArmStepX X H a.fa) (m + 1) t) ≠ .None := by
    intro m
    induction m with
    | zero => exact ⟨hstep1.1, hstep1.2, h1 t hprog rfl⟩
    | succ m ih =>
      have e : runX (ArmStepX X H a.fa) (m + 1 + 1) t =
          ArmStepX X H a.fa (runX (ArmStepX X H a.fa) (m + 1) t) := by
        rw [runX_add _ (m + 1) 1]; rfl
      rw [e, hfix _ ih.1 ih.2.1 ih.2.2]
      exact ih
  exact fun n => (hP n).2.2

/-- The linked call returns at the first return of the callee's machine. -/
theorem linkedCall_first {M : Arm.ArmState → Arm.ArmState} {a : Art} {s : Arm.ArmState} {n : Nat}
    (hret : RetOf a s (runX M n (enterAt a s)))
    (hfirst : ∀ i < n, ¬ RetOf a s (runX M i (enterAt a s))) :
    linkedCall M a s = Arm.set_program (runX M n (enterAt a s)) s.program := by
  classical
  have hex : ∃ n, RetOf a s (runX M n (enterAt a s)) := ⟨n, hret⟩
  unfold linkedCall
  rw [dif_pos hex]
  obtain ⟨hp, hmin⟩ := firstNat_spec _ hex
  have : firstNat _ hex = n := by
    rcases Nat.lt_trichotomy (firstNat _ hex) n with h | h | h
    · exact absurd hp (hfirst _ h)
    · exact h
    · exact absurd hret (hmin n h)
  rw [this]

/-- **Where a call of the function compiled as `a` returns to**, from the call at `pc`: outside
`a`'s code, or (a call into `a`'s own code: one copy of a recursive function) after a call
instruction of `a`'s code, not at its entry. -/
def RaOk (a : Art) (pc : BitVec 64) : Prop :=
  (∀ k < a.fb.words.size, pc + 4 ≠ a.base + BitVec.ofNat 64 (4 * k)) ∨
    (CallPc a.fa a.base pc ∧ pc + 4 ≠ a.base)

/-- **The linked call returns where the per-function theorem says**: a return (`RetOf`) of the
callee's machine at step `n` is the one `linkedCall` takes, when the return address is outside
the callee's code (past a return the machine stops with an error, `retStuck`), or after one of
its calls (`RaOk`) and no state of the run before `n` at an address after a call has the entry
`sp` (`PostTrace`: there the callee's `sp` is its body's, `frameDrop` below). -/
theorem linkedCall_eq {X : ExtSem} {H : ArmHooks} {a : Art} {lm : Std.HashMap Lbl Nat}
    (hl : a.fa.layout = .ok a.fb) (hm : labelOffsets a.fa.lines = .ok lm) {s : Arm.ArmState}
    (hra : RaOk a (Arm.r .PC s)) (hfd : 0 < frameDrop a.af) (hfd' : frameDrop a.af < 2 ^ 64)
    {n : Nat} (htr : PostTrace a.fa a.af a.base (ArmStepX X H a.fa) (enterAt a s) n)
    (hret : RetOf a s (runX (ArmStepX X H a.fa) n (enterAt a s))) :
    linkedCall (ArmStepX X H a.fa) a s =
      Arm.set_program (runX (ArmStepX X H a.fa) n (enterAt a s)) s.program := by
  refine linkedCall_first hret fun i hi hri => ?_
  rcases hra with hra | ⟨hcp, hne⟩
  · -- past a return outside the code the machine has an error
    have := retStuck (X := X) (H := H) hl hm hri.2.2.1 (by rw [hri.1]; exact hra) (n - i - 1)
    rw [← runX_add, show i + (n - i - 1 + 1) = n by omega] at this
    exact this hret.2.1
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- the entry is at the callee's base
      apply hne
      rw [← hri.1]
      simp [runX, enterAt, Arm.r_of_w_same]
    · -- after a call of the callee's code, its `sp` is the body's
      have hsp := htr i hi0 hi ⟨_, hcp, hri.1⟩
      have hse : spv (enterAt a s) = spv s := by
        simp only [spv, enterAt]
        rw [Arm.r_of_w_different (by simp), Arm.r_of_w_different (by simp), r_set_program]
      rw [hri.2.2.2, hse] at hsp
      have e := congrArg BitVec.toNat hsp
      have hlt := (spv s).isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfd'] at e
      omega

/-! ## `blr`: the call target the instruction names -/

/-- The target of the `blr` at the pc of `s`: the register its instruction word (in memory) names,
decoded as the machine decodes it. -/
def blrTarget (s : Arm.ArmState) : Option (BitVec 64) :=
  match Arm.decode_raw_inst (Arm.read_mem_bytes 4 (Arm.r .PC s) s) with
  | some (.BR (.Uncond_branch_reg i)) => some (Arm.r (.GPR i.Rn) s)
  | _ => none

/-- The function of `P` whose link-time address (`Xb.sym`) is `a`. -/
def symCallee (Xb : ExtSem) (P : Clif.Program) (a : BitVec 64) : Option Clif.Function :=
  P.funcs.find? (fun h => Xb.sym h.name 0 == a)

theorem toArmInst_blr (env : Env) {n : Nat} (hn : n ≤ 30) :
    Insn.toArmInst env (.blr (.x n)) = .ok (.BR (.Uncond_branch_reg
      { opc := 1, op2 := 31, op3 := 0, Rn := BitVec.ofNat 5 n, op4 := 0 })) := by
  simp [Insn.toArmInst, Insn.armFields, Reg.encZR, hn, Arm.ArmInst.norm, Functor.map, Except.map,
    bind, Except.bind, pure, Except.pure]

/-- At a `blr xn` line of the laid-out code whose words are in memory, the machine's target is
`xn`. -/
theorem blrTarget_of {fa : FnAsm} {fb : FnBin} {base : BitVec 64} {lm : Std.HashMap Lbl Nat}
    {t : Arm.ArmState} {j : Nat} {tt : Option Clif.TrapCode} {n : Nat}
    (hl : fa.layout = .ok fb) (hm : labelOffsets fa.lines = .ok lm)
    (hj : fa.lines.toList[j]? = some (.ins (.blr (.x n)) tt)) (hn : n < 29)
    (hpc : Arm.r .PC t = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (hmem : ∀ k w, fb.words[k]? = some w → Arm.read_mem_bytes 4 (base + BitVec.ofNat 64 (4 * k)) t = w) :
    blrTarget t = some (Arm.r (.GPR (rnum n)) t) := by
  obtain ⟨h4, w, henc, hw⟩ := FnAsm.layout_word hl hm hj rfl
  simp only [Line.encodeAt] at henc
  have hdec := Insn.decode_encode_of (toArmInst_blr _ (by omega)) henc
  have hread : Arm.read_mem_bytes 4 (Arm.r .PC t) t = w := by
    rw [hpc]
    have := hmem _ w hw
    rwa [show 4 * (lineOffset fa.lines.toList j / 4) = lineOffset fa.lines.toList j by omega] at this
  unfold blrTarget
  rw [hread, hdec]
  rfl

/-! ## The linked system -/

/-- `n` names a declaration of `g`, including `g` itself: the program functions an activation of
`g` calls directly (and, through a pointer, at least those: `LinkSys.MayCall`). -/
def DeclN (g : Clif.Function) (n : String) : Prop := n ∈ g.externs.map (·.2.name)

/-- `g` declares `n` as a non-colocated function: a direct call of it is lowered through the GOT
(`loadExtNameGot t n` and a `blr` of `t`; a colocated one is a `bl n`). -/
def GotDecl (g : Clif.Function) (n : String) : Prop :=
  ∃ e ∈ g.externs.map (·.2), e.name = n ∧ e.colocated = false

/-- **A linked program**: the functions `P` with their compiled images `A`; the base
environment (`base`: the CLIF semantics of the externs outside `P`; `Xb`, `Hb`: their machine
semantics and hooks, the link-time symbols and TLS); the link-time symbol addresses `syms`; the
addresses `F` outside the world of every activation (the entry activation's frame and its
callees' stack, the program's code); the code image (addresses `Img` holding `imgMem`); a return
address `raStar` outside all code (for the canonical call state); the stack `D` one call
level may use; and the CLIF run of a program callee at depth `M` (`crun M`: by default the
whole-program run of at most `M` steps; `LinkSys.CrunOk`). -/
structure LinkSys where
  P : Clif.Program
  A : Clif.Function → Art
  base : Clif.Env
  Xb : ExtSem
  Hb : ArmHooks
  syms : String → Option Nat
  F : BitVec 64 → Prop
  Img : BitVec 64 → Prop
  imgMem : Arm.Memory
  raStar : BitVec 64
  D : Nat
  crun : Nat → Clif.State → Clif.Outcome := fun M => Clif.runLoop base P M

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

/-- The most bytes the stack probes of a function of `P` write below its body's `sp`
(`probeBelow`, #581): the largest over `P`'s functions, `0` for a program without probes. -/
def pbMax : Nat := L.P.funcs.foldl (fun x g => max x (probeBelow (L.A g).af)) 0

theorem probeBelow_le_pbMax {g : Clif.Function} (hg : g ∈ L.P.funcs) :
    probeBelow (L.A g).af ≤ L.pbMax := by
  unfold pbMax
  suffices h : ∀ (l : List Clif.Function) (x : Nat),
      (g ∈ l → probeBelow (L.A g).af ≤ l.foldl (fun y g => max y (probeBelow (L.A g).af)) x) ∧
        x ≤ l.foldl (fun y g => max y (probeBelow (L.A g).af)) x from (h _ 0).1 hg
  intro l
  induction l with
  | nil => exact fun x => ⟨fun h => absurd h List.not_mem_nil, Nat.le_refl _⟩
  | cons g' l ih =>
    intro x
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max x (probeBelow (L.A g').af))
    refine ⟨fun h => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) h2
    · exact h1 h

/-- The callees' stack budget of an activation at level `M`: `D` per level, plus the bytes the
stack probes of the activation at the bottom write below its body's `sp` (`pbMax`, #581: the
budget also holds an activation's probes, `Budget`). For a program without probes `pbMax = 0`,
the former `D * M`. -/
def K (M : Nat) : Nat := L.D * M + L.pbMax

/-- The call hook of the linked machine: a `bl` of a function `g` of `P`, and a `blr` whose
target register holds `g`'s link-time address, run `pc g`; the other calls: the base hook. -/
def callHook (Hb : ArmHooks) (Xb : ExtSem) (P : Clif.Program)
    (pc : Clif.Function → Arm.ArmState → Arm.ArmState) (d : Option String) (s : Arm.ArmState) :
    Arm.ArmState :=
  match d with
  | some n => (match P.func? n with
    | some g => pc g s
    | none => Hb.call d s)
  | none => (match (blrTarget s).bind (symCallee Xb P) with
    | some g => pc g s
    | none => Hb.call none s)

/-- **The hooks of the linked machine**, by depth: at depth `M + 1` a call (`bl`, or `blr` of its
address) of a function `g` of `P` runs `g`'s code by the machine with the hooks of depth `M`
(`linkedCall`); at depth `0` it gives an error state. Other calls and TLS: the base hooks. -/
noncomputable def hooks : Nat → ArmHooks
  | 0 => ⟨callHook L.Hb L.Xb L.P (fun _ s => junkAt s), L.Hb.tls⟩
  | M + 1 => ⟨callHook L.Hb L.Xb L.P
      (fun g s => linkedCall (ArmStepX L.Xb (hooks M) (L.A g).fa) (L.A g) s), L.Hb.tls⟩

/-- The linked machine's call of the function `g` of `P` at depth `M`. -/
noncomputable def pcall : Nat → Clif.Function → Arm.ArmState → Arm.ArmState
  | 0, _, s => junkAt s
  | M + 1, g, s => linkedCall (ArmStepX L.Xb (L.hooks M) (L.A g).fa) (L.A g) s

theorem hooks_call (M : Nat) : (L.hooks M).call = callHook L.Hb L.Xb L.P (L.pcall M) := by
  cases M <;> rfl

/-- The machine of an activation of `g` at depth `M`. -/
noncomputable def mach (M : Nat) (g : Clif.Function) : Arm.ArmState → Arm.ArmState :=
  ArmStepX L.Xb (L.hooks M) (L.A g).fa

/-- `L` with the callee runs `c` (the machine side is `L`'s). -/
def withCrun (c : Nat → Clif.State → Clif.Outcome) : LinkSys := { L with crun := c }

theorem hooks_withCrun (c : Nat → Clif.State → Clif.Outcome) :
    ∀ M, (L.withCrun c).hooks M = L.hooks M
  | 0 => rfl
  | M + 1 => by simp only [hooks, hooks_withCrun c M]; rfl

theorem mach_withCrun (c : Nat → Clif.State → Clif.Outcome) (M : Nat) (g : Clif.Function) :
    (L.withCrun c).mach M g = L.mach M g := by
  simp only [mach, hooks_withCrun]; rfl

end LinkSys

/-- The registers of the register-passed parameters of a signature, in order. -/
def regLocs (sig : Clif.Signature) : List Reg :=
  (locsOf sig).filterMap fun l => match l with
    | .reg r => some r
    | .stack _ => none

theorem argLocs_size : ∀ (bytes : List Nat) (acc : Array ArgLoc) (nx st : Nat),
    (bytes.foldl (fun (p : Array ArgLoc × Nat × Nat) (b : Nat) =>
      if p.2.1 < 8 then (p.1.push (.reg (.x p.2.1)), p.2.1 + 1, p.2.2)
      else (p.1.push (.stack (alignTo p.2.2 (max b 8))), p.2.1, alignTo p.2.2 (max b 8) + max b 8))
      (acc, nx, st)).1.size = acc.size + bytes.length
  | [], _, _, _ => by simp
  | b :: bytes, acc, nx, st => by
    rw [List.foldl_cons]
    split <;> rw [argLocs_size] <;> simp <;> omega

theorem argLocs_fst (bytes : List Nat) : (argLocs bytes).1 =
    (bytes.foldl (fun (p : Array ArgLoc × Nat × Nat) (b : Nat) =>
      if p.2.1 < 8 then (p.1.push (.reg (.x p.2.1)), p.2.1 + 1, p.2.2)
      else (p.1.push (.stack (alignTo p.2.2 (max b 8))), p.2.1, alignTo p.2.2 (max b 8) + max b 8))
      (#[], 0, 0)).1.toList := rfl

theorem argLocs_length (bytes : List Nat) : (argLocs bytes).1.length = bytes.length := by
  rw [argLocs_fst, Array.length_toList, argLocs_size]
  simp

theorem locsOf_length (s : Clif.Signature) : (locsOf s).length = s.params.length ∨ locsOf s = [] := by
  unfold locsOf
  cases h : sigArgLocs s with
  | error e => exact .inr rfl
  | ok r =>
    obtain ⟨locs, n⟩ := r
    exact .inl (sigArgLocs_shape h).1

theorem filterMap_zip_length : ∀ (ls : List ArgLoc) (vs : List Clif.Val), ls.length = vs.length →
    ((ls.zip vs).filterMap fun q => match q.1 with | .reg _ => some q.2 | .stack _ => none).length =
      (ls.filterMap fun l => match l with | .reg r => some r | .stack _ => none).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, v :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    cases l <;> simp [List.filterMap_cons, filterMap_zip_length ls vs h]

/-- The register-passed arguments of a call are as many as the register parameters. -/
theorem argsAt_regLocs {s : Clif.Signature} {vals : List Clif.Val} {args : List CV}
    {w : Arm.ArmState} (h : ArgsAt s vals args w) : args.length = (regLocs s).length := by
  rw [← h.2.1.1]
  unfold regArgVals regLocs
  rcases locsOf_length s with hl | hl
  · exact filterMap_zip_length _ _ (by rw [hl, h.1])
  · rw [hl]; rfl

/-- `s` with the values `uses` in the registers `rs`. -/
def placeArgs (rs : List Reg) (uses : List CV) (s : Arm.ArmState) : Arm.ArmState :=
  (rs.zip uses).foldl (fun s p => setReg s p.1 p.2) s

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

open Classical in
/-- `w` with the code image. -/
noncomputable def withImg (w : Arm.ArmState) : Arm.ArmState :=
  setMem w fun a => if L.Img a then L.imgMem a else w.mem a

/-- **The canonical state of a call** of `g` with arguments `uses` from the world `w`: `w` with
the arguments in `g`'s parameter registers, the code image, and the pc before `raStar`. -/
noncomputable def canon (g : Clif.Function) (uses : List CV) (w : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (L.raStar - 4) (placeArgs (regLocs g.sig) uses (L.withImg w))

/-- A call site of `g`'s compiled code calling the function `h` of `P`. -/
def ProgSite (g : Clif.Function) (info : CallInfo) (h : Clif.Function) : Prop :=
  (L.A g).vcp.CallSite info ∧ ∃ n, info.dest = .sym n ∧ L.P.func? n = some h

/-- An indirect call with the call-site signature `sig` can enter `h`: `sig` matches `h`'s
signature (`Clif.Signature.abiMatch`: parameter types and purposes, return types;
`Clif.stepCallIndirect` is stuck otherwise, Cranelift's "the called function must match the
specified signature"). -/
def IndSigMatch (sig : Clif.Signature) (h : Clif.Function) : Prop :=
  sig.abiMatch h.sig = true

instance (sig : Clif.Signature) (h : Clif.Function) : Decidable (IndSigMatch sig h) :=
  inferInstanceAs (Decidable (_ = _))

/-- `h`'s parameter types are `sig`'s: what the per-function run checks at an indirect call
of `h` with the call-site signature `sig` (`Clif.callExternAt` checks the arguments against
`sig`, `h`'s entry against its own parameters). -/
def IndTyMatch (sig : Clif.Signature) (h : Clif.Function) : Prop :=
  Clif.AbiParam.tys h.sig.params = Clif.AbiParam.tys sig.params

instance (sig : Clif.Signature) (h : Clif.Function) : Decidable (IndTyMatch sig h) :=
  inferInstanceAs (Decidable (_ = _))

theorem IndSigMatch.ty {sig : Clif.Signature} {h : Clif.Function} (hm : IndSigMatch sig h) :
    IndTyMatch sig h :=
  (Clif.Signature.abiMatch_eq_true.mp hm).1.symm

theorem IndSigMatch.returns_length {sig : Clif.Signature} {h : Clif.Function}
    (hm : IndSigMatch sig h) : h.sig.returns.length = sig.returns.length := by
  have := congrArg List.length (Clif.Signature.abiMatch_eq_true.mp hm).2.2
  simpa [Clif.AbiParam.tys] using this.symm

/-- A matching call-site signature passes its parameters as the callee's signature does: the
byte sizes depend on the parameter types and purposes only, which `abiMatch` compares. -/
theorem IndSigMatch.paramBytes {sig : Clif.Signature} {h : Clif.Function}
    (hm : IndSigMatch sig h) : sigParamBytes sig = sigParamBytes h.sig := by
  obtain ⟨h1, h2, -⟩ := Clif.Signature.abiMatch_eq_true.mp hm
  unfold sigParamBytes sigArgs
  generalize sig.params = ps at h1 h2 ⊢
  generalize h.sig.params = qs at h1 h2 ⊢
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons q qs => simp [Clif.AbiParam.tys] at h1
  | cons p ps ih => cases qs with
    | nil => simp [Clif.AbiParam.tys] at h1
    | cons q qs =>
      simp only [Clif.AbiParam.tys, Clif.AbiParam.purposes, List.map_cons, List.cons.injEq]
        at h1 h2
      rw [List.mapM_cons, List.mapM_cons, ih qs h1.2 h2.2]
      simp only [sigArgBytes, h1.1, h2.1]

/-- A signature of the theorem's scope (`sigAbiOk`) whose parameter types are those of a
signature whose byte sizes compute has computing byte sizes too. -/
theorem sigParamBytes_ok_of_tys {s t : Clif.Signature} (habi : sigAbiOk s = true)
    (hty : Clif.AbiParam.tys s.params = Clif.AbiParam.tys t.params) {bytes : List Nat}
    (hb : sigParamBytes t = .ok bytes) : ∃ bytes', sigParamBytes s = .ok bytes' := by
  have hall : ∀ p ∈ s.params, p.purpose = .normal ∨ (p.purpose = .sret ∧ p.ty = .i64) := by
    simp only [sigAbiOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at habi
    exact habi.1.1.1
  unfold sigParamBytes sigArgs at hb ⊢
  generalize s.params = ps at hall hty ⊢
  generalize t.params = qs at hty hb
  induction ps generalizing qs bytes with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    cases qs with
    | nil => simp [Clif.AbiParam.tys] at hty
    | cons q qs =>
      simp only [Clif.AbiParam.tys, List.map_cons, List.cons.injEq] at hty
      obtain ⟨hpq, hty⟩ := hty
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hb ⊢
      have hp := hall p (by simp)
      have hall' : ∀ p ∈ ps, p.purpose = .normal ∨ (p.purpose = .sret ∧ p.ty = .i64) :=
        fun p' hp' => hall p' (by simp [hp'])
      split at hb
      · cases hb
      · rename_i b hq
        split at hb
        · cases hb
        · rename_i bs hqs
          obtain ⟨bs', hbs'⟩ := ih hall' qs hty hqs
          try simp only [pure, Except.pure] at hbs'
          rw [hbs']
          have hqi : q.ty ≠ .i128 := by
            intro h; simp [sigArgBytes, h, throw] at hq
          have hqv : q.ty.isVec = false := by
            cases h : q.ty.isVec <;> simp_all [sigArgBytes, throw]
          rcases hp with hn | ⟨hs, hi⟩
          · simp only [sigArgBytes, hn, hpq, beq_iff_eq, hqi, hqv, Bool.false_eq_true,
              ite_false, pure, Except.pure, bind, Except.bind]
            exact ⟨_, rfl⟩
          · exact ⟨8 :: bs', by simp [sigArgBytes, hs, hi, pure, Except.pure, bind, Except.bind]⟩

/-- **The arguments of an indirect call that entered a function of `P`**: with a call-site
signature of the theorem's scope whose parameter types are the callee's, and a callee with at
most 8 (register) parameters, the call site's argument placement (`ArgsAt sig`, S5) is the
callee's: both put every argument in a register. -/
theorem argsAt_of_tyMatch {sig : Clif.Signature} {h : Clif.Function} (habi : sigAbiOk sig = true)
    (hm : IndTyMatch sig h) {bytes : List Nat} (hb : sigParamBytes h.sig = .ok bytes)
    (hb8 : bytes.length ≤ 8) {vals : List Clif.Val} {args : List CV} {w : Arm.ArmState}
    (hvl : vals.length = h.sig.params.length) (ha : ArgsAt sig vals args w) :
    ArgsAt h.sig vals args w := by
  obtain ⟨bytes', hb'⟩ := sigParamBytes_ok_of_tys habi hm.symm hb
  have hl : sig.params.length = h.sig.params.length := by
    have := congrArg List.length hm
    simpa [Clif.AbiParam.tys] using this.symm
  have hl' : bytes'.length ≤ 8 := by
    rw [sigParamBytes_length hb', hl, ← sigParamBytes_length hb]; exact hb8
  exact (argsAt_iff_of_regs hb hb8 hvl).mpr ((argsAt_iff_of_regs hb' hl' ha.1).mp ha)

/-- The names an activation of `g` may call: the declarations of `g` (`DeclN`), including itself,
and, when `g` has indirect calls, every name with a link-time address (a pointer to a function of
`P`, e.g. a vtable slot, need not come from `g`'s declarations: `Clif.linkEnvN` resolves it
program-wide; `g` itself included: a pointer to `g` enters `g`'s whole-program run) that is no
function of `P` or a function of `P` whose signature one of `g`'s indirect calls matches
(`IndSigMatch`: the whole-program run enters no other). -/
def MayCall (g : Clif.Function) (n : String) : Prop :=
  DeclN g n ∨ (¬ Clif.IndFree g ∧ L.syms n ≠ none ∧
    ∀ h, L.P.func? n = some h → ∃ sig ∈ indSigs g, IndSigMatch sig h)

/-- `h` is a callee of `g`: a call site of `g`'s compiled code calls it, `g` declares it, or `g`
may reach it (`MayCall`: through a pointer). -/
def Callee (g h : Clif.Function) : Prop :=
  (∃ info, L.ProgSite g info h) ∨ (∃ e ∈ g.externs.map (·.2), L.P.func? e.name = some h) ∨
    (h ∈ L.P.funcs ∧ L.MayCall g h.name)

/-- **A stack budget for the callees of each activation** (`κ M g`: the stack below the body's
`sp` that an activation of `g` at depth `M` gives its callees): a callee's frame and its own
callees' budget one level down fit in the caller's, and the budget holds the bytes that the stack
probes of a running activation of `g` write below its body's `sp` (`probeBelow`, #581: inside
its callees' budget; `StackAvail`). `fun M _ => K M` is one (`budget_K`, every frame at most `D`);
for a program without recursion a depth-independent one exists (`FV/E2E/StackBound.lean`). -/
def Budget (κ : Nat → Clif.Function → Nat) : Prop :=
  (∀ M, ∀ g ∈ L.P.funcs, ∀ h, L.Callee g h → frameDrop (L.A h).af + κ M h ≤ κ (M + 1) g) ∧
    ∀ M, ∀ g ∈ L.P.funcs, probeBelow (L.A g).af ≤ κ M g

theorem budget_step {κ : Nat → Clif.Function → Nat} (hκ : L.Budget κ) {M : Nat} (hM : 0 < M)
    {g h : Clif.Function} (hg : g ∈ L.P.funcs) (hc : L.Callee g h) :
    frameDrop (L.A h).af + κ (M - 1) h ≤ κ M g := by
  have := hκ.1 (M - 1) g hg h hc
  rwa [Nat.sub_add_cancel hM] at this

/-- The functions of `P` an activation of `g` may enter through an address (`blr`): those it may
call (`MayCall`) that it declares non-colocated (`DeclN`, `GotDecl`: a direct call through the
GOT) or that one of its indirect calls can enter, the call-site signature matching `h`'s
(`IndSigMatch`: `Clif.stepCallIndirect` checks it in the whole-program run, `Clif.callExternAt`
through the linked environment's `sigOf` in the per-function one) and as many results. -/
def IndTo (g h : Clif.Function) : Prop :=
  L.MayCall g h.name ∧ ((DeclN g h.name ∧ GotDecl g h.name) ∨
    ∃ sig ∈ indSigs g, IndSigMatch sig h ∧ h.sig.returns.length = sig.returns.length)

/-- The functions of `P` a `blr` of `g` through the vreg `t` may enter: those `g` may enter
through an address (`IndTo`), and at a call through the GOT (`GotV`: `t` holds the GOT entry of
`n` at every call through it, the VCode's `loadExtNameGot t n` before the call) only the one
named `n`. -/
def BlrTo (g : Clif.Function) (t : Nat) (h : Clif.Function) : Prop :=
  L.IndTo g h ∧ ∀ n, GotV (L.A g).vcp t n → n = h.name

/-- Some program callee has an outgoing-argument area or a slot region: its activations from the
canonical and the actual caller state differ there, so the linking needs non-interference. -/
def NeedNI : Prop :=
  ∃ g ∈ L.P.funcs, ∃ h, L.Callee g h ∧ ((RAFrame.compute (L.A h).vcp (L.A h).rf).intBase ≠ 0 ∨
    (RAFrame.compute (L.A h).vcp (L.A h).rf).size ≠ (L.A h).af.frameSize - clobberBytes (L.A h).af.saves)

/-- Some program callee has stack slots: the CLIF semantics must place them at their compiled
frame addresses (the slot-placement oracle `Clif.Mem.place`). -/
def NeedSlots : Prop := ∃ g ∈ L.P.funcs, ∃ h, L.Callee g h ∧ h.slots ≠ []

/-- **The slot-placement oracle's frames of the linked program**: a function of `P` drops its
compiled frame (`frameDrop`) and has its slots at the slot base plus their layout offsets. -/
def frames (n : String) : Option (Nat × (Clif.SlotId → Nat)) :=
  (L.P.func? n).map fun h => (frameDrop (L.A h).af,
    fun id => (L.A h).af.slotBase + ((slotLayout h.slots).1.lookup id).getD 0)

/-- The CLIF memory's slot-placement oracle has the running activation's stack pointer `c` and
the program's frames. -/
def PlaceAt (cm : Clif.Mem) (c : BitVec 64) : Prop :=
  ∃ sps, cm.place = some ⟨c :: sps, L.frames, none⟩

/-- When the external semantics at depth `M` defines a call of `g` from world `w`: the callee's
stack (its frame and its callees' budget) fits below `sp` outside the world and the code, no
error, and the call's arguments (the stack-passed ones in the world, outside `F`) and the world
are related to CLIF arguments and memory (whose slot-placement oracle has the world's `sp`, when
program callees have slots) on which `g`'s callee run at depth `M` (`crun M`) returns. -/
def Cond (κ : Nat → Clif.Function → Nat) (M : Nat) (F : BitVec 64 → Prop) (g : Clif.Function) (uses : List CV)
    (w : Arm.ArmState) : Prop :=
  0 < M ∧ Arm.r .ERR w = .None ∧ (spv w).toNat % 16 = 0 ∧
  frameDrop (L.A g).af + κ (M - 1) g ≤ (spv w).toNat ∧
  (∀ a, StackBelow (frameDrop (L.A g).af + κ (M - 1) g) (spv w) a → F a ∧ ¬ L.Img a) ∧
  ∃ vals cm cs rvals cm', MemRel F L.syms cm w ∧ ArgsAt g.sig vals uses w ∧
    StackArgsAvoid F g.sig vals w ∧ (L.NeedSlots → L.PlaceAt cm (spv w)) ∧
    Clif.initState L.P g.name vals cm = .ok cs ∧ L.crun M cs = .returned rvals cm'

open Classical in
/-- A call of the function `g` of `P` at depth `M`: the results (x0.., one per declared return;
an `sret` function's struct pointer, returned in x8 as in Cranelift, #587, is not a call result:
Cranelift's call site defines no value for it) and world of the linked machine's call of `g`
from the canonical state, when `Cond` holds and that call returned. -/
noncomputable def progX (κ : Nat → Clif.Function → Nat) (M : Nat) (F : BitVec 64 → Prop) (g : Clif.Function) (uses : List CV)
    (w : Arm.ArmState) : Option (List CV × Arm.ArmState) :=
  if L.Cond κ M F g uses w ∧ Arm.r .ERR (L.pcall M g (L.canon g uses w)) = .None then
    some ((List.range g.sig.returns.length).map fun j =>
        regVal (L.pcall M g (L.canon g uses w)) (.x j),
      L.pcall M g (L.canon g uses w))
  else none

open Classical in
/-- **The external semantics of an activation of `g` at depth `M`**: a call (`bl`) of a function
of `P` is `progX`, as is an indirect call (`blr`) whose target is the address of a function of
`P` that `g` may enter through an address (`IndTo`: declared non-colocated, or with a link-time
address and a signature one of `g`'s indirect calls matches; `g` itself included) with as many
register parameters as the call has arguments (otherwise undefined); the rest is the base's. -/
noncomputable def X (κ : Nat → Clif.Function → Nat) (M : Nat) (g : Clif.Function) (F : BitVec 64 → Prop) : ExtSem where
  call d uses w := match d with
    | some n => (match L.P.func? n with
      | some h => L.progX κ M F h uses w
      | none => L.Xb.call d uses w)
    | none => (match uses with
      | u :: args => (match symCallee L.Xb L.P (lo64 u) with
        | some h => if L.IndTo g h ∧ args.length = (regLocs h.sig).length then
            L.progX κ M F h args w else none
        | none => L.Xb.call none uses w)
      | [] => L.Xb.call none uses w)
  sym := L.Xb.sym
  tp := L.Xb.tp
  tlsFlags := L.Xb.tlsFlags

open Classical in
/-- **The per-function environment of `g` at depth `M`**: the linked environment with the callee
runs `crun M` (`linkEnvR`), without the functions of `P` that `g` may not reach (`MayCall`). The
whole-program run of `g` calls none of them (a function of `P` that `g` neither declares nor has
a matching indirect call to is entered only through a mismatched signature, where
`Clif.stepCallIndirect` is stuck), so it is a run of the program without functions under `envR`
(`Clif.runLoop_linkR`, `CrunOk.link`). -/
noncomputable def envR (M : Nat) (g : Clif.Function) : Clif.Env where
  extern n := if (L.P.func? n).isSome ∧ ¬ L.MayCall g n then none
    else (Clif.linkEnvR L.P L.base (L.crun M)).extern n
  names := (Clif.linkEnvR L.P L.base (L.crun M)).names
  sigOf := (Clif.linkEnvR L.P L.base (L.crun M)).sigOf

open Classical in
/-- **The CLIF environment of an activation of `g` at depth `M`** with stack pointer `c`:
`envR` (`linkEnvR` without the functions of `P` that `g` may not reach, `MayCall`), the
functions of `P` called only from a memory whose slot-placement oracle has `c` (when program
callees have slots). The run of `P.bare` from `g`'s activation stays in its frame
(`step_envOf`), so it is the run under `envR`. -/
noncomputable def envOf (M : Nat) (g : Clif.Function) (c : BitVec 64) : Clif.Env where
  extern n := if (L.P.func? n).isSome ∧ ¬ L.MayCall g n then none
    else if (L.P.func? n).isSome then ((Clif.linkEnvR L.P L.base (L.crun M)).extern n).map
      fun G vals cm => if L.NeedSlots → L.PlaceAt cm c then G vals cm else .stuck "slot placement"
    else (Clif.linkEnvR L.P L.base (L.crun M)).extern n
  names := (Clif.linkEnvR L.P L.base (L.crun M)).names
  sigOf := (Clif.linkEnvR L.P L.base (L.crun M)).sigOf

/-- **The callee runs of the linked system are whole-program runs** (`crun M`: the CLIF run of a
program callee at depth `M`): a returning or trapping one is a whole-program run of some fuel
(`runs`), none returns at depth `0` (`zero`), and a complete one at a positive depth is a complete
run of the program without functions whose program calls are the callee runs one level down
(`link`, as `Clif.runLoop_linkR`). The default (`fun M => Clif.runLoop L.base L.P M`) is one
(`crunOk_std`); so are the runs of a fixed fuel with at most `M` nested levels
(`Clif.runD`, `crunOk_peak`). -/
class CrunOk : Prop where
  runs : ∀ M, Clif.RunsOf L.base L.P (L.crun M)
  zero : ∀ s vals cm, L.crun 0 s ≠ .returned vals cm
  link : ∀ M, 0 < M → ∀ f ∈ L.P.funcs, ∀ s : Clif.State, Clif.LInv L.P s →
    Clif.LInv (L.P.only f) s → (¬ Clif.IndFree f → s.mem.symbols = L.syms) → ∀ (E : Clif.Env),
    E.names = (Clif.linkEnvR L.P L.base (L.crun (M - 1))).names →
    E.sigOf = (Clif.linkEnvR L.P L.base (L.crun (M - 1))).sigOf →
    (∀ n, L.P.func? n = none → E.extern n = (Clif.linkEnvR L.P L.base (L.crun (M - 1))).extern n) →
    (∀ h ∈ L.P.funcs, (h.name ∈ f.externs.map (·.2.name) ∨
      (L.syms h.name ≠ none ∧ ∃ d, Clif.IndSig f d ∧ d.abiMatch h.sig = true)) →
      E.extern h.name = (Clif.linkEnvR L.P L.base (L.crun (M - 1))).extern h.name) →
    (∀ msg, L.crun M s ≠ .stuck msg) → L.crun M s ≠ .outOfFuel →
    ∃ m, Clif.runLoop E L.P.bare m s = L.crun M s

end LinkSys

/-- The call-site signature of an indirect call of `g` is one of `indSigs g`. -/
theorem indSig_mem {g : Clif.Function} {d : Clif.Signature} (h : Clif.IndSig g d) :
    d ∈ indSigs g := by
  obtain ⟨b, hb, ⟨st, hst, sig, callee, args, hi, hl⟩ | ⟨callee, args, et, ht, hl⟩⟩ := h
  · simp only [indSigs, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inl (List.mem_filterMap.mpr ⟨st, hst, by simp [hi, hl]⟩)⟩
  · simp only [indSigs, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inr (by simp [ht, hl])⟩

/-- `E₁` is `E₂` without some externs: the same names and signatures, and each extern is `E₂`'s
or none. -/
def EnvRestricts (E₁ E₂ : Clif.Env) : Prop :=
  E₁.names = E₂.names ∧ (∀ n, E₁.extern n = none ∨ E₁.extern n = E₂.extern n) ∧
    E₁.sigOf = E₂.sigOf

theorem ofRes_restrict {α : Type} {X : Clif.Res α} {k₁ k₂ : α → Clif.StepResult}
    (h : ∀ a, X = .ok a → k₁ a = k₂ a ∨ ∃ m, k₁ a = .stuck m) :
    Clif.StepResult.ofRes X k₁ = Clif.StepResult.ofRes X k₂ ∨
      ∃ m, Clif.StepResult.ofRes X k₁ = .stuck m := by
  cases X with
  | ok a => exact h a rfl
  | _ => exact .inl rfl

theorem callCont_restrict {E₁ E₂ : Clif.Env} (hE : EnvRestricts E₁ E₂) {p : Clif.Program}
    {t : Clif.State} {rest : List Clif.Stmt} {rs : List Clif.ValueId} {ext : Clif.ExtFunc}
    {vals : List Clif.Val} :
    Opt.callCont E₁ p t rest rs ext vals = Opt.callCont E₂ p t rest rs ext vals ∨
      ∃ m, Opt.callCont E₁ p t rest rs ext vals = .stuck m := by
  cases hp : p.func? ext.name with
  | some _ => left; simp only [Opt.callCont, hp]
  | none =>
    rcases hE.2.1 ext.name with h | h
    · right
      refine ⟨s!"unknown callee %{ext.name}", ?_⟩
      simp only [Opt.callCont, hp, h]
    · left; simp only [Opt.callCont, hp, h]

theorem callExternAt_restrict {E₁ E₂ : Clif.Env} (hE : EnvRestricts E₁ E₂) {p : Clif.Program}
    {mem : Clif.Mem} {d : Clif.Signature} {a : Nat} {vals : List Clif.Val} :
    Clif.callExternAt E₁ p mem d a vals = Clif.callExternAt E₂ p mem d a vals ∨
      ∃ m, Clif.callExternAt E₁ p mem d a vals = .stuck m := by
  unfold Clif.callExternAt
  rw [hE.1, hE.2.2]
  cases (E₂.names ++ p.externNames).find? (fun n => mem.symbols n == some a) with
  | none => exact .inl rfl
  | some n =>
    simp only [Clif.Res.ofOption_some, Clif.Res.ok_bind]
    rcases hE.2.1 n with h | h
    · rw [h]; exact .inr ⟨_, rfl⟩
    · rw [h]; exact .inl rfl

theorem indCont_restrict {E₁ E₂ : Clif.Env} (hE : EnvRestricts E₁ E₂) {p : Clif.Program}
    {t : Clif.State} {rest : List Clif.Stmt} {rs : List Clif.ValueId} {sig : Nat}
    {d : Clif.Signature} {a : Nat} {v : List Clif.Val} :
    Clif.indCont E₁ p t rest rs sig d a v = Clif.indCont E₂ p t rest rs sig d a v ∨
      ∃ m, Clif.indCont E₁ p t rest rs sig d a v = .stuck m := by
  unfold Clif.indCont
  cases hf : p.funcs.find? (fun f => t.mem.symbols f.name == some a) with
  | some _ => exact .inl rfl
  | none =>
    rcases callExternAt_restrict (p := p) (mem := t.mem) (d := d) (a := a) (vals := v) hE with
      h | ⟨m, h⟩
    · left; simp only [h]
    · right; exact ⟨m, by simp only [h, Clif.StepResult.ofRes_stuck]⟩

/-- A step under a restriction of `E₂` is `E₂`'s step or stuck (from a frame of a function of
`P`, any program `p`). -/
theorem step_restrict {E₁ E₂ : Clif.Env} (hE : EnvRestricts E₁ E₂) {p P : Clif.Program}
    (hP : ∀ f ∈ P.funcs, Clif.LinkFree f) {s : Clif.State} (hI : Clif.LFrame P s.frame) :
    Clif.step E₁ p s = Clif.step E₂ p s ∨ ∃ m, Clif.step E₁ p s = .stuck m := by
  rcases Clif.step_shape s with ⟨fn, args, et, hb, ht⟩ | ⟨callee, args, et, hb, ht⟩ |
    ⟨st, rest, sig, callee, args, hb, hi⟩ | hci
  · rw [Clif.step_try _ _ s hb ht, Clif.step_try _ _ s hb ht]
    exact ofRes_restrict fun ⟨n, b, bc⟩ _ => ofRes_restrict fun ⟨ext, vals⟩ _ => callCont_restrict hE
  · rw [Clif.step_tryInd _ _ s hb ht, Clif.step_tryInd _ _ s hb ht]
    exact ofRes_restrict fun ⟨n, b, bc⟩ _ => ofRes_restrict fun ⟨d, a, v⟩ _ => indCont_restrict hE
  · rw [Clif.step_ind _ _ s hb hi, Clif.step_ind _ _ s hb hi]
    exact ofRes_restrict fun ⟨d, a, v⟩ _ => indCont_restrict hE
  · rw [Opt.step_eq_lift _ _ s hci, Opt.step_eq_lift _ _ s hci]
    cases hl : Opt.lstep s.frame s.mem with
    | call ext vals rs rest => exact callCont_restrict hE
    | tail ext vals => exact absurd hl (Clif.lstep_ne_tail hP hI)
    | _ => exact .inl rfl

/-- A step under a restriction of `E₂` that is not stuck is `E₂`'s. -/
theorem step_of_restrict {E₁ E₂ : Clif.Env} (hE : EnvRestricts E₁ E₂) {p P : Clif.Program}
    (hP : ∀ f ∈ P.funcs, Clif.LinkFree f) {s : Clif.State} (hI : Clif.LFrame P s.frame)
    {r : Clif.StepResult} (hs : Clif.step E₁ p s = r) (hr : ∀ m, r ≠ .stuck m) :
    Clif.step E₂ p s = r := by
  rcases step_restrict (p := p) hE hP hI with h | ⟨m, h⟩
  · rw [← h, hs]
  · exact absurd (hs.symm.trans h) (hr m)

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

/-- `envR` is `linkEnvR` without some externs. -/
theorem envR_restricts {M : Nat} {g : Clif.Function} :
    EnvRestricts (L.envR M g) (Clif.linkEnvR L.P L.base (L.crun M)) := by
  refine ⟨rfl, fun n => ?_, rfl⟩
  simp only [envR]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A reachable extern of `envR` is the linked environment's. -/
theorem envR_of {M : Nat} {g : Clif.Function} {n : String}
    (h : L.P.func? n = none ∨ L.MayCall g n) :
    (L.envR M g).extern n = (Clif.linkEnvR L.P L.base (L.crun M)).extern n := by
  simp only [envR]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · simp [h] at h1
  · exact h2 h

/-- **The whole-program run of `g` is a run of `P.bare` under `envR`** (`Clif.runLoop_linkN`): a
function of `P` that `g` declares (including itself), or one that one of its
indirect calls can enter (a call-site signature matching the callee's,
`Clif.Signature.abiMatch`), is one `g` may reach. -/
theorem envR_link {M : Nat} {g : Clif.Function} (hnd : (L.P.funcs.map (·.name)).Nodup) :
    ∀ h ∈ L.P.funcs, (h.name ∈ g.externs.map (·.2.name) ∨
      (L.syms h.name ≠ none ∧ ∃ d, Clif.IndSig g d ∧ d.abiMatch h.sig = true)) →
      (L.envR M g).extern h.name = (Clif.linkEnvR L.P L.base (L.crun M)).extern h.name := by
  intro h hh hc
  refine L.envR_of (.inr ?_)
  rcases hc with hd | ⟨hsy, d, hdS, hm⟩
  · exact .inl hd
  · refine .inr ⟨hdS.not_indFree, hsy, fun h' hpf => ?_⟩
    obtain ⟨hh', hn'⟩ := Clif.Program.func?_some hpf
    rw [Clif.name_inj hnd hh' hh hn']
    exact ⟨d, indSig_mem hdS, hm⟩

/-- A function of `P` that `g` may reach and enters through an indirect call with its parameter
types: one whose signature one of `g`'s indirect calls matches, or one `g` declares (`indSig`). -/
theorem indReach {g h : Clif.Function} (hpf : L.P.func? h.name = some h)
    (hm : L.MayCall g h.name) {sig : Clif.Signature} (hsig : sig ∈ indSigs g)
    (hty : IndTyMatch sig h) :
    (∃ sig ∈ indSigs g, IndSigMatch sig h) ∨ (DeclN g h.name ∧ ∃ sig ∈ indSigs g, IndTyMatch sig h) := by
  rcases hm with hd | ⟨-, -, hall⟩
  · exact .inr ⟨hd, sig, hsig, hty⟩
  · exact .inl (hall h hpf)

end LinkSys

/-! ## CLIF helpers -/

/-- The declared returns are the first ABI returns (`sigRets`: an `sret` signature without
returns adds the struct pointer). -/
theorem returns_le_sigRets (s : Clif.Signature) : s.returns.length ≤ (sigRets s).length := by
  unfold sigRets
  split
  · split
    · rename_i h; simp [List.isEmpty_iff.mp h]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-! ## CLIF: runs that enter no function with stack slots keep the live allocations -/

/-- The externs of `env` create no allocation: an address valid after a call was valid before. -/
def NoAllocEnv (env : Clif.Env) : Prop :=
  ∀ n g, env.extern n = some g → ∀ vals m rvals m', g vals m = .returned rvals m' →
    ∀ a k, m'.valid a k = true → m.valid a k = true

section ValidKeep
open Clif Opt

theorem store_allocs {w : Nat} {m : Mem} {fl a n} {x : BitVec w} {m'}
    (h : m.store fl a n x = .ok m') : m'.allocs = m.allocs := by
  simp only [Mem.store, Res.bind_eq_ok, Res.pure_eq_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem evalInst_allocs {fr mem i vals mem'} (h : evalInst fr mem i = .ok (vals, mem')) :
    mem'.allocs = mem.allocs := by
  cases i <;> simp only [evalInst, Res.bind_eq_ok, Res.pure_eq_ok, Prod.mk.injEq] at h
  all_goals (repeat' (first | obtain ⟨_, _, h⟩ := h | split at h)) <;>
    (try simp only [Res.pure_eq_ok, Prod.mk.injEq, Res.bind_eq_ok] at h) <;>
    (repeat' (first | obtain ⟨_, _, h⟩ := h | split at h))
  all_goals first | rfl | exact store_allocs ‹_›

theorem lstep_next_allocs {fr m fr' m'} (h : lstep fr m = .next fr' m') : m'.allocs = m.allocs := by
  obtain ⟨func, regs, slots, body, term⟩ := fr
  cases body with
  | nil =>
    simp only [lstep] at h
    cases term <;> simp only [LRes.ofRes] at h <;> (repeat' split at h) <;> (try contradiction) <;>
      (cases h; rfl)
  | cons st rest =>
    simp only [lstep] at h
    split at h
    · simp only [LRes.ofRes] at h; split at h <;> contradiction
    · simp only [LRes.ofRes] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      exact evalInst_allocs ‹_›

theorem valid_free {m : Mem} {bs : List Nat} {a k : Nat} (h : (m.free bs).valid a k = true) :
    m.valid a k = true := by
  simp only [Mem.valid, Mem.free, List.any_eq_true, List.mem_filter] at h ⊢
  obtain ⟨x, ⟨hx, -⟩, hc⟩ := h
  exact ⟨x, hx, hc⟩

theorem valid_of_allocs {m m' : Mem} (h : m'.allocs = m.allocs) {a k : Nat}
    (hv : m'.valid a k = true) : m.valid a k = true := by
  simpa [Mem.valid, h] using hv

theorem enterSlots_nil {g : Function} (hs : g.slots = []) (mem : Mem) :
    ∃ pl, enterSlots g mem = ([], { mem with place := pl }) := by
  unfold enterSlots
  rw [hs]
  split
  · exact ⟨mem.place, rfl⟩
  · split
    · rw [initSlots_nil]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Entering a function without stack slots changes only the slot-placement oracle. -/
theorem enterFunc_noSlots {g : Function} {vals : List Val} {mem mem' : Mem} {fr : Clif.Frame}
    (hs : g.slots = []) (h : enterFunc g vals mem = .ok (fr, mem')) :
    fr.slots = [] ∧ ∃ pl, mem' = { mem with place := pl } := by
  obtain ⟨_, _, _, _, _, _, hal, -⟩ := Opt.enterFunc_ok h
  obtain ⟨pl, hpl⟩ := enterSlots_nil hs mem
  rw [hpl, Prod.mk.injEq] at hal
  exact ⟨hal.1.symm, pl, hal.2.symm⟩

theorem callCont_valid {env : Clif.Env} {p : Program} {t : State} {rest : List Stmt}
    {rs : List ValueId} {ext : ExtFunc} {vals : List Val} {s1 : State} (hna : NoAllocEnv env)
    (hslot : ∀ g, p.func? ext.name = some g → g.slots = [])
    (h : Opt.callCont env p t rest rs ext vals = .next s1) :
    ∀ a k, s1.mem.valid a k = true → t.mem.valid a k = true := by
  intro a k hv
  unfold Opt.callCont at h
  split at h
  · rename_i g hg
    split at h
    · obtain ⟨⟨fr', mem'⟩, he, h⟩ := Opt.StepResult.ofRes_eq_next h
      cases h
      obtain ⟨-, pl, rfl⟩ := enterFunc_noSlots (hslot g hg) he
      exact hv
    · cases h
  · split at h
    · rename_i gsem hgs
      split at h
      · rename_i rvals mem' hr
        split at h
        · unfold continueWith at h
          split at h
          · cases h
            exact hna _ _ hgs _ _ _ _ hr a k hv
          · cases h
        · cases h
      all_goals cases h
    · cases h

/-- **A whole-program step keeps the live allocations** when the functions it enters have no
stack slots (the declared ones; with indirect calls, those with an address) and the externs
create none. -/
theorem step_valid {P : Program} (hP : ∀ g ∈ P.funcs, LinkFree g) {env : Clif.Env} (hna : NoAllocEnv env)
    (hsl : ∀ g ∈ P.funcs, ∀ fn e h, g.extern? fn = some e → P.func? e.name = some h → h.slots = [])
    {s : State} (hI : LInv P s)
    (haddr : (∃ k ∈ P.funcs, ¬ IndFree k) → ∀ h ∈ P.funcs, s.mem.symbols h.name ≠ none → h.slots = []) :
    (∀ s1, step env P s = .next s1 → ∀ a k, s1.mem.valid a k = true → s.mem.valid a k = true) ∧
    (∀ v m, step env P s = .done v m → ∀ a k, m.valid a k = true → s.mem.valid a k = true) := by
  have hcall : ∀ (t : State) rest rs ext vals fn args, t.mem = s.mem → t.frame.func = s.frame.func →
      Opt.callArgs t.frame fn args = .ok (ext, vals) → ∀ s1,
      Opt.callCont env P t rest rs ext vals = .next s1 →
      ∀ a k, s1.mem.valid a k = true → s.mem.valid a k = true := by
    intro t rest rs ext vals fn args htm htf hca s1 hc a k hv
    rw [← htm]
    refine callCont_valid hna (fun g hg => hsl _ hI.1.1 fn ext g ?_ hg) hc a k hv
    rw [← htf]; exact Opt.callArgs_extern hca
  -- an indirect call from a frame of a function with indirect calls
  have hind : ∀ (t : State) rest rs sig d a' v, t.mem = s.mem → ¬ IndFree s.frame.func → ∀ s1,
      indCont env P t rest rs sig d a' v = .next s1 →
      ∀ a k, s1.mem.valid a k = true → s.mem.valid a k = true := by
    intro t rest rs sig d a' v htm hnf s1 hc a k hv
    rw [← htm]
    rcases indCont_next hc with ⟨-, g, mem', hg, he, hm, hsym⟩ | ⟨-, -, n, g, rv, hg, hr⟩
    · obtain ⟨-, pl, hpl⟩ :=
        enterFunc_noSlots (haddr ⟨_, hI.1.1, hnf⟩ g hg (by rw [← htm, hsym]; simp)) he
      rw [hm, hpl] at hv
      exact hv
    · exact hna _ _ hg _ _ _ _ hr a k hv
  have hnfT : ∀ callee args et, s.frame.body = [] → s.frame.term = .tryCallIndirect callee args et →
      ¬ IndFree s.frame.func := fun callee args et hb ht hif => by
    rcases hI.1 with ⟨-, ⟨b0, hb0, -, ht0⟩ | ⟨-, bc0, ht0⟩⟩
    · exact (hif b0 hb0).2 callee args et (ht0.symm.trans ht)
    · rw [ht] at ht0; cases ht0
  have hnfS : ∀ st rest sig callee args, s.frame.body = st :: rest →
      st.inst = .callIndirect sig callee args → ¬ IndFree s.frame.func :=
    fun st rest sig callee args hb hi hif => by
    rcases hI.1 with ⟨-, ⟨b0, hb0, hsuf, -⟩ | ⟨hnil, -⟩⟩
    · exact (hif b0 hb0).1 st (hsuf.subset (by rw [hb]; simp)) sig callee args hi
    · rw [hnil] at hb; cases hb
  rcases step_shape s with ⟨fn, args, et, hb, ht⟩ | ⟨callee, args, et, hb, ht⟩ |
    ⟨st, rest, sig, callee, args, hb, hi⟩ | hci
  · refine ⟨fun s1 h => ?_, fun v m h => ?_⟩
    · rw [step_try env P s hb ht] at h
      obtain ⟨⟨n, b, bc⟩, -, h⟩ := Opt.StepResult.ofRes_eq_next h
      obtain ⟨⟨ext, vals⟩, hca, h⟩ := Opt.StepResult.ofRes_eq_next h
      exact hcall (tryState s bc) [] _ ext vals fn args rfl rfl hca s1 h
    · rw [step_try env P s hb ht] at h
      obtain ⟨⟨n, b, bc⟩, -, h⟩ := ofRes_eq_done h
      obtain ⟨⟨ext, vals⟩, -, h⟩ := ofRes_eq_done h
      exact absurd h callCont_ne_done
  · refine ⟨fun s1 h => ?_, fun v m h => ?_⟩
    · rw [step_tryInd env P s hb ht] at h
      obtain ⟨⟨n, b, bc⟩, -, h⟩ := Opt.StepResult.ofRes_eq_next h
      obtain ⟨⟨d, a', w⟩, -, h⟩ := Opt.StepResult.ofRes_eq_next h
      exact hind (tryState s bc) [] _ _ d a' w rfl (hnfT _ _ _ hb ht) s1 h
    · rw [step_tryInd env P s hb ht] at h
      obtain ⟨⟨n, b, bc⟩, -, h⟩ := ofRes_eq_done h
      obtain ⟨⟨d, a', w⟩, -, h⟩ := ofRes_eq_done h
      exact absurd h indCont_ne_done
  · refine ⟨fun s1 h => ?_, fun v m h => ?_⟩
    · rw [step_ind env P s hb hi] at h
      obtain ⟨⟨d, a', w⟩, -, h⟩ := Opt.StepResult.ofRes_eq_next h
      exact hind s rest st.results sig d a' w rfl (hnfS _ _ _ _ _ hb hi) s1 h
    · rw [step_ind env P s hb hi] at h
      obtain ⟨⟨d, a', w⟩, -, h⟩ := ofRes_eq_done h
      exact absurd h indCont_ne_done
  · rw [Opt.step_eq_lift env P s hci]
    refine ⟨fun s1 h => ?_, fun v m h => ?_⟩
    · cases hl : Opt.lstep s.frame s.mem with
      | next fr1 m1 =>
        rw [hl] at h; cases h
        exact fun a k hv => valid_of_allocs (lstep_next_allocs hl) hv
      | call ext vals rs rest =>
        rw [hl] at h
        obtain ⟨st, fn, args, -, -, -, hca⟩ := Opt.lstep_call_inv hl
        exact hcall s rest rs ext vals fn args rfl rfl hca s1 h
      | ret vals =>
        rw [hl] at h
        rw [returnValues_mem.1 s1 h]
        exact fun a k hv => valid_free (by rwa [Mem.leave_valid] at hv)
      | tail ext vals => exact absurd hl (lstep_ne_tail hP hI.1)
      | trap c => rw [hl] at h; cases h
      | stuck m => rw [hl] at h; cases h
    · cases hl : Opt.lstep s.frame s.mem with
      | ret vals =>
        rw [hl] at h
        rw [returnValues_mem.2 v m h]
        exact fun a k hv => valid_free (by rwa [Mem.leave_valid] at hv)
      | call ext vals rs rest => rw [hl] at h; exact absurd h callCont_ne_done
      | tail ext vals => exact absurd hl (lstep_ne_tail hP hI.1)
      | next fr1 m1 => rw [hl] at h; cases h
      | trap c => rw [hl] at h; cases h
      | stuck m => rw [hl] at h; cases h

/-- **A returning whole-program run keeps the live allocations** (functions entered without stack
slots: the declared ones, and with indirect calls those with an address; externs that create
none and, with indirect calls, keep the symbols). -/
theorem runLoop_valid {P : Program} (hP : ∀ g ∈ P.funcs, LinkFree g) {env : Clif.Env}
    (hna : NoAllocEnv env)
    (hsl : ∀ g ∈ P.funcs, ∀ fn e h, g.extern? fn = some e → P.func? e.name = some h → h.slots = []) :
    ∀ (N : Nat) (s : State) (vals : List Val) (mem : Mem), LInv P s →
      ((∃ k ∈ P.funcs, ¬ IndFree k) → Opt.EnvKeepsSymbols env ∧
        ∀ h ∈ P.funcs, s.mem.symbols h.name ≠ none → h.slots = []) →
      runLoop env P N s = .returned vals mem → ∀ a k, mem.valid a k = true → s.mem.valid a k = true
  | 0, _, _, _, _, _, h => by simp at h
  | N + 1, s, vals, mem, hI, hind, h => by
    rw [runLoop_succ'] at h
    have hsv := step_valid hP hna hsl hI (fun hk => (hind hk).2)
    cases hs : step env P s with
    | next s1 =>
      rw [hs] at h
      intro a k hv
      have hind1 : (∃ k ∈ P.funcs, ¬ IndFree k) → Opt.EnvKeepsSymbols env ∧
          ∀ h ∈ P.funcs, s1.mem.symbols h.name ≠ none → h.slots = [] := fun hk =>
        ⟨(hind hk).1, fun h hh hs1 => (hind hk).2 h hh (by
          rw [← (step_symbols hP (hind hk).1 hI).1 s1 hs]; exact hs1)⟩
      exact hsv.1 s1 hs a k
        (runLoop_valid hP hna hsl N s1 vals mem (step_next_linv hP hI hs).1 hind1 h a k hv)
    | done v m =>
      rw [hs] at h
      simp only [afterStep, Outcome.returned.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hsv.2 v m hs
    | trapped c => rw [hs] at h; cases h
    | stuck m => rw [hs] at h; cases h

end ValidKeep

/-- A returning run never reaches a trapping step. -/
theorem reach_not_trapped {env : Clif.Env} {p : Clif.Program} :
    ∀ {fuel : Nat} {cs : Clif.State} {vals : List Clif.Val} {cm : Clif.Mem},
      Clif.runLoop env p fuel cs = .returned vals cm → ∀ {s : Clif.State}, Reach env p cs s →
      ∀ c, Clif.step env p s ≠ .trapped c := by
  intro fuel cs vals cm hrun s hr
  induction hr generalizing fuel with
  | refl s =>
    intro c hc
    cases fuel with
    | zero => cases hrun
    | succ n => rw [Clif.runLoop_succ, hc] at hrun; cases hrun
  | step hs _ ih =>
    cases fuel with
    | zero => cases hrun
    | succ n =>
      rw [Clif.runLoop_succ, hs] at hrun
      exact ih hrun

/-- **A returning run of the program without functions satisfies the run premises**
(`TrapsExplicit`: it reaches no trapping step; its indirect calls enter no function). -/
theorem trapsExplicit_of_returned {env : Clif.Env} {P : Clif.Program} {cs : Clif.State}
    {fuel : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (hrun : Clif.runLoop env P.bare fuel cs = .returned vals cm) : TrapsExplicit env P.bare cs where
  stmt := fun s c _ _ hr hs _ => absurd hs (reach_not_trapped hrun hr c)
  tryCall := fun s c _ _ _ hr hs _ _ => absurd hs (reach_not_trapped hrun hr c)
  tryCallInd := fun s c _ _ _ hr hs _ _ => absurd hs (reach_not_trapped hrun hr c)
  indirect := fun _ _ _ _ _ _ _ _ _ _ _ _ g hg => by simp at hg
  tryIndirect := fun _ _ _ _ _ _ _ _ _ _ g hg => by simp at hg

/-- The entry state of a function without stack slots: no slots, the memory unchanged but for
the slot-placement oracle. -/
theorem initState_noSlots {P : Clif.Program} {h : Clif.Function} {n : String}
    {vals : List Clif.Val} {cm : Clif.Mem} {cs : Clif.State} (hf : P.func? n = some h)
    (hs : h.slots = []) (hi : Clif.initState P n vals cm = .ok cs) :
    cs.frame.slots = [] ∧ ∃ pl, cs.mem = { cm with place := pl } := by
  simp only [Clif.initState, hf, Clif.Res.ofOption_some, Clif.Res.ok_bind] at hi
  cases he : Clif.enterFunc h vals cm with
  | ok r =>
    rw [he] at hi
    obtain ⟨fr, mem'⟩ := r
    simp only [Clif.Res.ok_bind, Clif.Res.pure_eq, Clif.Res.ok.injEq] at hi
    subst hi
    exact enterFunc_noSlots hs he
  | trap => rw [he] at hi; cases hi
  | stuck => rw [he] at hi; cases hi

/-! ## Stack and frame arithmetic -/

theorem off_toNat (a sp : BitVec 64) (D : Nat) (hD : D ≤ sp.toNat) :
    ((a - (sp - BitVec.ofNat 64 D)).toNat < D ↔ a.toNat < sp.toNat ∧ sp.toNat ≤ a.toNat + D) ∧
    (a.toNat < (sp - BitVec.ofNat 64 D).toNat ↔ a.toNat < sp.toNat - D) ∧
    (sp - BitVec.ofNat 64 D).toNat = sp.toNat - D := by
  have hsp := sp.isLt
  have ha := a.isLt
  have hB : (sp - BitVec.ofNat 64 D).toNat = sp.toNat - D := by
    rw [BitVec.toNat_sub_of_le] <;> simp only [BitVec.le_def, BitVec.toNat_ofNat] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  refine ⟨?_, by rw [hB], hB⟩
  rw [BitVec.toNat_sub, hB]
  rcases Nat.lt_or_ge a.toNat (sp.toNat - D) with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - (sp.toNat - D) + a.toNat = (a.toNat - (sp.toNat - D)) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem frameWG_noSlots {K : Nat} {af : AFunc} {G : BitVec 64 → Prop} {u : Arm.ArmState}
    {a : BitVec 64} (hfr : af.frame = true) (hroom : af.frameSize + 16 + K ≤ (spv u).toNat) :
    frameWG K 0 af.frameSize af G u a ↔
      StackBelow (af.frameSize + 16 + K) (spv u) a ∨ CodeAddr u a ∨ G a := by
  have hd : frameDrop af = af.frameSize + 16 := by simp [frameDrop, hfr]
  obtain ⟨h1, h2, h3⟩ := off_toNat a (spv u) (af.frameSize + 16) (by omega)
  simp only [frameWG, frameW, frameF, StackBelow, hd]
  constructor
  · rintro (((⟨-, h⟩ | ⟨-, h⟩ | hc) | ⟨hl, hr⟩) | hg)
    · exact .inl (by have := h1.1 (by omega); omega)
    · exact .inl (by have := h1.1 h; omega)
    · exact .inr (.inl hc)
    · rw [h3] at hr; exact .inl (by have := h2.1 hl; omega)
    · exact .inr (.inr hg)
  · rintro (⟨hl, hr⟩ | hc | hg)
    · by_cases hb : a.toNat < (spv u).toNat - (af.frameSize + 16)
      · exact .inl (.inr ⟨h2.2 hb, by rw [h3]; omega⟩)
      · have := h1.2 ⟨hl, by omega⟩
        by_cases hs : (a - (spv u - BitVec.ofNat 64 (af.frameSize + 16))).toNat < af.frameSize
        · exact .inl (.inl (.inl ⟨Nat.zero_le _, hs⟩))
        · exact .inl (.inl (.inr (.inl ⟨by omega, this⟩)))
    · exact .inl (.inl (.inr (.inr hc)))
    · exact .inr hg

/-- The `n` bytes from `sp` (no wrap). -/
def OutAt (n : Nat) (sp a : BitVec 64) : Prop := sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + n

theorem intBase_le_size (vc : VCode) (rf : RFunc) :
    (RAFrame.compute vc rf).intBase ≤ (RAFrame.compute vc rf).size := by
  obtain ⟨h1, h2, h3, -⟩ := compute_facts vc rf
  by_cases hfs : rf.floatStack = true <;> simp [hfs] at h2 <;> omega

/-- The bytes `[sp + lo, sp + hi)` (no wrap): a frame's slot region. -/
def SlotAt (lo hi : Nat) (sp a : BitVec 64) : Prop := sp.toNat + lo ≤ a.toNat ∧ a.toNat < sp.toNat + hi

/-- `frameWG` outside the code and `G`: the frame's dead stack but the outgoing area and the
slot gap `[hi, frameSize − clobberBytes)` (Cranelift's frame: the clobber area at the top of
the frame, under fp/lr, belongs to the activation like the slots; before #479 the gap ran to
`frameSize`). -/
theorem frameWG_out {K lo hi : Nat} {af : AFunc} {G : BitVec 64 → Prop} {u : Arm.ArmState}
    {a : BitVec 64} (hfr : af.frame = true) (hroom : af.frameSize + 16 + K ≤ (spv u).toNat)
    (hlo : lo ≤ hi) (hhi : hi ≤ af.frameSize - clobberBytes af.saves) :
    frameWG K lo hi af G u a ↔
      (StackBelow (af.frameSize + 16 + K) (spv u) a ∧
        ¬ OutAt lo (spv u - BitVec.ofNat 64 (af.frameSize + 16)) a ∧
        ¬ SlotAt hi (af.frameSize - clobberBytes af.saves)
          (spv u - BitVec.ofNat 64 (af.frameSize + 16)) a) ∨
        CodeAddr u a ∨ G a := by
  have hd : frameDrop af = af.frameSize + 16 := by simp [frameDrop, hfr]
  obtain ⟨h1, h2, h3⟩ := off_toNat a (spv u) (af.frameSize + 16) (by omega)
  have hsp := (spv u).isLt
  have ha := a.isLt
  have hsub : ∀ (b : BitVec 64), (spv u).toNat - (af.frameSize + 16) ≤ b.toNat →
      (b - (spv u - BitVec.ofNat 64 (af.frameSize + 16))).toNat =
        b.toNat - ((spv u).toNat - (af.frameSize + 16)) := by
    intro b hb
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h3]; exact hb), h3]
  have hbel : a.toNat < (spv u).toNat - (af.frameSize + 16) →
      (a - (spv u - BitVec.ofNat 64 (af.frameSize + 16))).toNat =
        2 ^ 64 - ((spv u).toNat - (af.frameSize + 16)) + a.toNat := by
    intro hb
    rw [BitVec.toNat_sub, h3, Nat.mod_eq_of_lt (by omega)]
  simp only [frameWG, frameW, frameF, StackBelow, hd, OutAt, SlotAt, h3]
  constructor
  · rintro (((⟨hl, h⟩ | ⟨hl, h⟩ | hc) | ⟨hl, hr⟩) | hg)
    · by_cases hb : (spv u).toNat - (af.frameSize + 16) ≤ a.toNat
      · rw [hsub a hb] at hl h; exact .inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rw [hbel (Nat.not_le.mp hb)] at h; omega
    · by_cases hb : (spv u).toNat - (af.frameSize + 16) ≤ a.toNat
      · rw [hsub a hb] at hl h; exact .inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rw [hbel (Nat.not_le.mp hb)] at h; omega
    · exact .inr (.inl hc)
    · exact .inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact .inr (.inr hg)
  · rintro (⟨⟨hl, hr⟩, hno, hns⟩ | hc | hg)
    · by_cases hb : a.toNat < (spv u).toNat - (af.frameSize + 16)
      · exact .inl (.inr ⟨by omega, by omega⟩)
      · have e := hsub a (Nat.not_lt.mp hb)
        by_cases hs : (a - (spv u - BitVec.ofNat 64 (af.frameSize + 16))).toNat < hi
        · exact .inl (.inl (.inl ⟨by rw [e]; omega, hs⟩))
        · exact .inl (.inl (.inr (.inl ⟨by rw [e]; omega, by rw [e]; omega⟩)))
    · exact .inl (.inl (.inr (.inr hc)))
    · exact .inr hg

/-- The slot region of the computed frame lies below the clobber area. -/
theorem size_le_frameBody {vc : VCode} {rf : RFunc} {af : AFunc} (h : lowerRFunc vc rf = .ok af) :
    (RAFrame.compute vc rf).size ≤ af.frameSize - clobberBytes af.saves := by
  have h1 := (compute_saveBase vc rf).1
  rw [(lowerRFunc_ok h).1.1, (lowerRFunc_saves h).2]
  omega

theorem size_le_frameSize {vc : VCode} {rf : RFunc} {af : AFunc} (h : lowerRFunc vc rf = .ok af) :
    (RAFrame.compute vc rf).size ≤ af.frameSize := by
  have := size_le_frameBody h
  omega

/-- No code in the `n` bytes below `sp` gives the stack room. -/
theorem stackRoom_of {n : Nat} {u : Arm.ArmState} (hn : n ≤ (spv u).toNat)
    (hc : ∀ a, CodeAddr u a → ¬ StackBelow n (spv u) a) : StackRoom n u := by
  refine ⟨hn, fun a ha => ?_⟩
  have := (off_toNat a (spv u) n hn).1
  apply Classical.byContradiction
  intro hlt
  exact hc a ha (this.1 (by omega))

/-! ## Entering a callee, the canonical state -/

theorem r_enterAt (a : Art) (u : Arm.ArmState) {f : Arm.StateField} (h1 : f ≠ .PC)
    (h2 : f ≠ .GPR 30#5) : Arm.r f (enterAt a u) = Arm.r f u := by
  simp only [enterAt]
  rw [Arm.r_of_w_different h1, Arm.r_of_w_different h2, r_set_program]

@[simp] theorem pc_enterAt (a : Art) (u : Arm.ArmState) : Arm.r .PC (enterAt a u) = a.base := by
  simp only [enterAt, Arm.r_of_w_same]

theorem x30_enterAt (a : Art) (u : Arm.ArmState) : xreg 30 (enterAt a u) = Arm.r .PC u + 4 := by
  simp only [enterAt, xreg]
  rw [Arm.r_of_w_different (by simp)]
  exact Arm.r_of_w_same

@[simp] theorem mem_enterAt (a : Art) (u : Arm.ArmState) : (enterAt a u).mem = u.mem := by
  simp only [enterAt]
  exact Arm.mem_w_of_mem_eq (Arm.mem_w_of_mem_eq rfl _ _) _ _

@[simp] theorem program_enterAt (a : Art) (u : Arm.ArmState) :
    (enterAt a u).program = a.fb.program a.base := by
  simp only [enterAt, Arm.w_program, program_set_program]

theorem spv_enterAt (a : Art) (u : Arm.ArmState) : spv (enterAt a u) = spv u :=
  r_enterAt a u (by simp) (by simp)

theorem regVal_enterAt (a : Art) (u : Arm.ArmState) {r : Reg} (hr : r.isArgReg = true) :
    regVal (enterAt a u) r = regVal u r := by
  cases r with
  | x n =>
    simp only [Reg.isArgReg, decide_eq_true_eq] at hr
    simp only [regVal]
    rw [r_enterAt a u (by simp) (fun e => by
      have := congrArg (fun f => match f with | Arm.StateField.GPR i => i.toNat | _ => 0) e
      simp [rnum_toNat (show n < 32 by omega)] at this; omega)]
  | v n => simp only [regVal]; rw [r_enterAt a u (by simp) (by simp)]
  | _ => simp [Reg.isArgReg] at hr

theorem r_withImg (L : LinkSys) (w : Arm.ArmState) (f : Arm.StateField) :
    Arm.r f (L.withImg w) = Arm.r f w := r_setMem f w _

open Classical in
theorem mem_withImg (L : LinkSys) (w : Arm.ArmState) (a : BitVec 64) :
    (L.withImg w).mem a = if L.Img a then L.imgMem a else w.mem a := by
  classical
  simp only [LinkSys.withImg, mem_setMem]

@[simp] theorem program_withImg (L : LinkSys) (w : Arm.ArmState) :
    (L.withImg w).program = w.program := rfl

/-- The value a register holds after `setReg` (an X register keeps 64 bits). -/
def setVal : Reg → CV → CV
  | .x _, v => ofX (lo64 v)
  | _, v => v

theorem regVal_setReg_same {s : Arm.ArmState} {r : Reg} {v : CV} (hr : r.isArgReg = true) :
    regVal (setReg s r v) r = setVal r v := by
  cases r with
  | x n => simp [regVal, setVal, Arm.r_of_w_same, ofX]
  | v n => simp [regVal, setVal, Arm.r_of_w_same]
  | _ => simp [Reg.isArgReg] at hr

theorem regVal_setReg_ne {s : Arm.ArmState} {r r' : Reg} {v : CV} (hr : r.isArgReg = true)
    (hr' : r'.isArgReg = true) (hne : r ≠ r') : regVal (setReg s r' v) r = regVal s r := by
  cases r <;> cases r' <;> simp only [Reg.isArgReg, decide_eq_true_eq] at hr hr' <;>
    (try simp at hr) <;> (try simp at hr')
  · rename_i n m
    simp only [setReg_x, regVal]
    rw [Arm.r_of_w_different]
    intro e
    injection e with e
    exact rnum_ne (by omega) (by omega) (fun h => hne (by rw [h])) e
  · simp only [setReg_v, regVal]; rw [Arm.r_of_w_different (by simp)]
  · simp only [setReg_x, regVal]; rw [Arm.r_of_w_different (by simp)]
  · rename_i n m
    simp only [setReg_v, regVal]
    rw [Arm.r_of_w_different]
    intro e
    injection e with e
    exact rnum_ne (by omega) (by omega) (fun h => hne (by rw [h])) e

theorem r_setReg {s : Arm.ArmState} {r : Reg} {v : CV} (hr : r.isArgReg = true)
    {f : Arm.StateField} (hf : ¬ Masked f) : Arm.r f (setReg s r v) = Arm.r f s := by
  cases r with
  | x n =>
    simp only [Reg.isArgReg, decide_eq_true_eq] at hr
    simp only [setReg_x]
    exact Arm.r_of_w_different (fun e => hf (by subst e; exact Masked_gpr (by omega) (by omega)))
  | v n =>
    simp only [setReg_v]
    exact Arm.r_of_w_different (fun e => hf (by subst e; trivial))
  | _ => rfl

theorem mem_setReg (s : Arm.ArmState) (r : Reg) (v : CV) : (setReg s r v).mem = s.mem := by
  cases r <;> simp only [setReg] <;> first | rfl | exact Arm.mem_w_of_mem_eq rfl _ _

theorem program_setReg (s : Arm.ArmState) (r : Reg) (v : CV) :
    (setReg s r v).program = s.program := by
  cases r <;> simp only [setReg] <;> first | rfl | exact Arm.w_program

theorem placeArgs_cons (r : Reg) (rs : List Reg) (u : CV) (us : List CV) (s : Arm.ArmState) :
    placeArgs (r :: rs) (u :: us) s = placeArgs rs us (setReg s r u) := rfl

theorem placeArgs_nil_left (us : List CV) (s : Arm.ArmState) : placeArgs [] us s = s := rfl

theorem placeArgs_nil_right (rs : List Reg) (s : Arm.ArmState) : placeArgs rs [] s = s := by
  cases rs <;> rfl

theorem placeArgs_r : ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState),
    (∀ r ∈ rs, r.isArgReg = true) → ∀ f, ¬ Masked f → Arm.r f (placeArgs rs us s) = Arm.r f s
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => by rw [placeArgs_nil_right]
  | r :: rs, u :: us, s, h, f, hf => by
    rw [placeArgs_cons, placeArgs_r rs us _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) f hf,
      r_setReg (h r (List.mem_cons_self ..)) hf]

theorem placeArgs_mem : ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState),
    (placeArgs rs us s).mem = s.mem
  | [], _, _ => rfl
  | _ :: _, [], _ => by rw [placeArgs_nil_right]
  | r :: rs, u :: us, s => by rw [placeArgs_cons, placeArgs_mem rs us, mem_setReg]

theorem placeArgs_program : ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState),
    (placeArgs rs us s).program = s.program
  | [], _, _ => rfl
  | _ :: _, [], _ => by rw [placeArgs_nil_right]
  | r :: rs, u :: us, s => by rw [placeArgs_cons, placeArgs_program rs us, program_setReg]

theorem placeArgs_regVal_ne : ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState) {r : Reg},
    (∀ r' ∈ rs, r'.isArgReg = true) → r.isArgReg = true → r ∉ rs →
      regVal (placeArgs rs us s) r = regVal s r
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => by rw [placeArgs_nil_right]
  | r0 :: rs, u :: us, s, r, h, hr, hn => by
    rw [placeArgs_cons, placeArgs_regVal_ne rs us _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
      hr (fun h' => hn (List.mem_cons_of_mem _ h')),
      regVal_setReg_ne hr (h r0 (List.mem_cons_self ..)) (fun e => hn (e ▸ List.mem_cons_self ..))]

theorem placeArgs_regVal : ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState) {j : Nat} {r : Reg}
    {u : CV}, rs.Nodup → (∀ r' ∈ rs, r'.isArgReg = true) → rs[j]? = some r → us[j]? = some u →
      regVal (placeArgs rs us s) r = setVal r u
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp at h
  | r0 :: rs, u0 :: us, s, j, r, u, hnd, harg, hr, hu => by
    rw [placeArgs_cons]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hu
      subst hr hu
      rw [placeArgs_regVal_ne rs us _ (fun r' hr' => harg r' (List.mem_cons_of_mem _ hr'))
        (harg _ (List.mem_cons_self ..)) (List.nodup_cons.mp hnd).1,
        regVal_setReg_same (harg _ (List.mem_cons_self ..))]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hr hu
      exact placeArgs_regVal rs us _ (List.nodup_cons.mp hnd).2
        (fun r' hr' => harg r' (List.mem_cons_of_mem _ hr')) hr hu

theorem vHolds_setVal {v : Clif.Val} {r : Reg} {u : CV} (hw : v.ty.width ≤ 64) (h : VHolds v u) :
    VHolds v (setVal r u) := by
  cases r with
  | x n =>
    simp only [setVal, VHolds, ofX, lo64] at h ⊢
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ hw]
    exact h
  | _ => exact h

/-! ## The operands of a call -/

theorem zip_fixed : ∀ (os : List Operand) (rs : List Reg) (fr : List Reg),
    os.length = rs.length → os.length = fr.length →
    (∀ (i : Nat) (o : Operand) (r : Reg), os[i]? = some o → fr[i]? = some r → o.con = .fixed r) →
    (∀ p ∈ os.zip (rs.map Loc.reg), ∀ r, p.1.con = .fixed r → p.2 = .reg r) → rs = fr
  | [], [], [], _, _, _, _ => rfl
  | o :: os, r :: rs, f :: fr, h1, h2, hc, hf => by
    have e := hf (o, .reg r) (by simp) f (hc 0 o f rfl rfl)
    simp only [Loc.reg.injEq] at e
    subst e
    congr 1
    exact zip_fixed os rs fr (by simpa using h1) (by simpa using h2)
      (fun i o' r' h h' => hc (i + 1) o' r' h h')
      (fun p hp r' hr' => hf p (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp) r' hr')
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2

theorem callRegs_eq {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    (hsz : (retOps Lu ++ callDefOps Ld).length = regs.size)
    (hfix : ∀ p ∈ ((retOps Lu ++ callDefOps Ld).toArray.zip (regs.map Loc.reg)).toList, ∀ r,
      p.1.con = .fixed r → p.2 = .reg r) :
    regs.toList = Lu.map (·.2) ++ Ld.map (·.1) := by
  apply zip_fixed (retOps Lu ++ callDefOps Ld) regs.toList _ (by simpa using hsz)
    (by simp [retOps, callDefOps])
  · intro i o r ho hr
    rw [List.getElem?_append] at ho hr
    simp only [retOps, callDefOps, List.length_map] at ho hr
    split at ho
    · rw [if_pos (by assumption)] at hr
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ho hr
      obtain ⟨q, hq, rfl⟩ := ho
      obtain ⟨q', hq', rfl⟩ := hr
      rw [hq] at hq'; cases hq'; rfl
    · rw [if_neg (by assumption)] at hr
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ho hr
      obtain ⟨q, hq, rfl⟩ := ho
      obtain ⟨q', hq', rfl⟩ := hr
      rw [hq] at hq'; cases hq'; rfl
  · intro p hp r hr
    exact hfix p (by simpa using hp) r hr

theorem call_zip {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    (hr : regs.toList = Lu.map (·.2) ++ Ld.map (·.1)) :
    ((retOps Lu ++ callDefOps Ld).toArray.zip regs).toList =
      (retOps Lu).zip (Lu.map (·.2)) ++ (callDefOps Ld).zip (Ld.map (·.1)) := by
  rw [Array.toList_zip, hr, List.toList_toArray, List.zip_append (by simp [retOps])]

theorem map_zip_retOps (s : Arm.ArmState) : ∀ Lu : List (Nat × Reg),
    ((retOps Lu).zip (Lu.map (·.2))).map (fun p => regVal s p.2) = Lu.map (fun q => regVal s q.2)
  | [] => rfl
  | q :: Lu => by
    have := map_zip_retOps s Lu
    simp only [retOps, List.map_cons, List.zip_cons_cons] at this ⊢
    rw [this]

theorem call_useVals {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    (hr : regs.toList = Lu.map (·.2) ++ Ld.map (·.1)) (s : Arm.ArmState) :
    useVals (retOps Lu ++ callDefOps Ld).toArray regs s = Lu.map (fun q => regVal s q.2) := by
  simp only [useVals, call_zip hr, List.filter_append]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · rw [List.append_nil]; exact map_zip_retOps s Lu
  · intro p hp
    have := (List.of_mem_zip hp).1
    simp only [callDefOps, List.mem_map] at this
    obtain ⟨q, -, e⟩ := this
    rw [← e]; simp [Operand.isUse]
  · intro p hp
    have := (List.of_mem_zip hp).1
    simp only [retOps, List.mem_map] at this
    obtain ⟨q, -, e⟩ := this
    rw [← e]; simp [Operand.isUse]

theorem call_defs {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    (hr : regs.toList = Lu.map (·.2) ++ Ld.map (·.1)) :
    ((retOps Lu ++ callDefOps Ld).toArray.zip regs).toList.filter (·.1.isDef) =
      (callDefOps Ld).zip (Ld.map (·.1)) := by
  rw [call_zip hr, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr]
  · rfl
  · intro p hp
    have := (List.of_mem_zip hp).1
    simp only [callDefOps, List.mem_map] at this
    obtain ⟨q, -, e⟩ := this
    rw [← e]; simp [Operand.isDef]
  · intro p hp
    have := (List.of_mem_zip hp).1
    simp only [retOps, List.mem_map] at this
    obtain ⟨q, -, e⟩ := this
    rw [← e]; simp [Operand.isDef]

theorem assign_call_sym {n : String} {us ds : List (Reg × Reg)} {regs : Array Reg} {i' : MInst}
    (h : (MInst.call ⟨.sym n, us, ds⟩).assign regs = .ok i') :
    ∃ us' ds', i' = .call ⟨.sym n, us', ds'⟩ := by
  unfold MInst.assign at h
  simp only [MInst.visitOperands, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
    StateT.run] at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      split at hv
      · cases hv
      · split at hv
        · cases hv
        · simp only [Except.ok.injEq] at hv
          subst hv
          exact ⟨_, _, rfl⟩

theorem assign_call_reg {tv : Nat} {us ds : List (Reg × Reg)} {regs : Array Reg} {i' : MInst}
    (h : (MInst.call ⟨.reg (.vreg tv .int), us, ds⟩).assign regs = .ok i') :
    ∃ r0 us' ds', regs[0]? = some r0 ∧ i' = .call ⟨.reg r0, us', ds'⟩ := by
  unfold MInst.assign at h
  simp only [MInst.visitOperands, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
    StateT.run, get, set, getThe, MonadStateOf.get, StateT.get, MonadStateOf.set, StateT.set] at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      cases h0 : regs[0]? with
      | none => rw [h0] at hv; simp [throw, throwThe, MonadExceptOf.throw, StateT.lift] at hv
      | some r0 =>
        rw [h0] at hv
        simp only [StateT.pure, pure, Except.pure] at hv
        split at hv
        · cases hv
        · split at hv
          · cases hv
          · simp only [Except.ok.injEq] at hv
            subst hv
            exact ⟨r0, _, _, rfl, rfl⟩



theorem callRegs_eq_reg {tv : Nat} {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    (hsz : (tgtOp tv :: (retOps Lu ++ callDefOps Ld)).length = regs.size)
    (hfix : ∀ p ∈ ((tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray.zip (regs.map Loc.reg)).toList,
      ∀ r, p.1.con = .fixed r → p.2 = .reg r) :
    ∃ r0, regs.toList = r0 :: (Lu.map (·.2) ++ Ld.map (·.1)) := by
  obtain ⟨l⟩ := regs
  cases l with
  | nil => simp at hsz
  | cons r0 rs =>
    refine ⟨r0, ?_⟩
    have := callRegs_eq (regs := rs.toArray) (by simpa using hsz) (fun p hp r hr => hfix p (by
      simp only [Array.toList_zip, List.toList_toArray, Array.toList_map, List.map_cons,
        List.zip_cons_cons, List.mem_cons] at hp ⊢
      exact .inr hp) r hr)
    simpa using this


theorem call_useVals_reg {tv : Nat} {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    {r0 : Reg} (hr : regs.toList = r0 :: (Lu.map (·.2) ++ Ld.map (·.1))) (s : Arm.ArmState) :
    useVals (tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray regs s =
      regVal s r0 :: Lu.map (fun q => regVal s q.2) := by
  have h2 : regs = (r0 :: (Lu.map (·.2) ++ Ld.map (·.1))).toArray := by
    rw [← hr]
  have hrest := call_useVals (Lu := Lu) (Ld := Ld) (regs := (Lu.map (·.2) ++ Ld.map (·.1)).toArray)
    (by simp) s
  rw [h2]
  simp only [useVals, Array.toList_zip, List.toList_toArray, List.zip_cons_cons, List.filter_cons,
    show (tgtOp tv).isUse = true from rfl, ↓reduceIte, List.map_cons] at hrest ⊢
  rw [hrest]


theorem call_defs_reg {tv : Nat} {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} {regs : Array Reg}
    {r0 : Reg} (hr : regs.toList = r0 :: (Lu.map (·.2) ++ Ld.map (·.1))) :
    ((tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray.zip regs).toList.filter (·.1.isDef) =
      (callDefOps Ld).zip (Ld.map (·.1)) := by
  have h2 : regs = (r0 :: (Lu.map (·.2) ++ Ld.map (·.1))).toArray := by
    rw [← hr]
  have hrest := call_defs (Lu := Lu) (Ld := Ld) (regs := (Lu.map (·.2) ++ Ld.map (·.1)).toArray)
    (by simp)
  rw [h2]
  simp only [Array.toList_zip, List.toList_toArray, List.zip_cons_cons, List.filter_cons,
    show (tgtOp tv).isDef = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  exact hrest


/-! ## The premises and the induction statement -/

/-- The destination of a call as the hooks see it (`bl name`: `some name`; `blr`: `none`). -/
def destOf (info : CallInfo) : Option String :=
  match info.dest with
  | .sym n => some n
  | .reg _ => none

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

/-- A call outside `P` (an extern of the base environment, or `blr`). -/
def BaseDest (d : Option String) : Prop := d = none ∨ ∃ n, d = some n ∧ L.P.func? n = none

/-- **The premises of the linked program** (`backend_correct_program`): the program and its
compilation, the scope of this layer, the link layout, and the base environment's contracts. -/
structure Ok : Prop where
  /-- distinct names, no `return_call` -/
  names : (L.P.funcs.map (·.name)).Nodup
  free : ∀ g ∈ L.P.funcs, Clif.LinkFree g
  subset : ∀ g ∈ L.P.funcs, InSubset L.P.bare g
  compiled : ∀ g ∈ L.P.funcs, CompiledEither g (L.A g).k (L.A g).vc (L.A g).vcp (L.A g).rf
    (L.A g).af (L.A g).fa (L.A g).fb
  covered : ∀ g ∈ L.P.funcs, FormsCovered ⟨(L.A g).fa.k, (L.A g).af.slotBase⟩ (L.A g).vcp
  /-- scope: the outgoing-argument area of a function holds the stack-passed arguments of the
  functions of `P` it declares (checked per declaration; vacuous for register-only signatures) -/
  outFits : ∀ g ∈ L.P.funcs, ∀ e ∈ g.externs.map (·.2), (L.P.func? e.name).isSome →
    ∀ (i off : Nat) (p : Clif.AbiParam), (locsOf e.sig)[i]? = some (ArgLoc.stack off) →
      e.sig.params[i]? = some p →
      off + p.ty.bytes ≤ (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase
  /-- the base externs create no allocation (needed only when a function of `P` has an
  outgoing-argument area: the callees' runs keep it free of live CLIF bytes) -/
  baseNoAlloc : (∃ g ∈ L.P.funcs, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase ≠ 0) →
    NoAllocEnv L.base
  argRegs : ∀ g ∈ L.P.funcs, (regLocs g.sig).Nodup ∧ (∀ r ∈ regLocs g.sig, r.isArgReg = true) ∧
    ∀ p ∈ g.sig.params, p.ty.width ≤ 64
  /-- an `sret` function's returns carry its ABI results (the struct pointer: `lowerFunction`
  appends it to every `return`), checked on the compiled code -/
  sretRets : ∀ g ∈ L.P.funcs, g.sig.params.any (·.purpose == .sret) = true → ∀ us,
    (L.A g).vc.RetsSite us → (sigRets g.sig).length ≤ us.length
  /-- layout: a function called from `P` without stack slots has no slot region, and the slots
  of one with stack slots fit in its slot region (checked per function; the slot layout of
  `lowerFunction`) -/
  calleeFrame : ∀ g ∈ L.P.funcs, ∀ h, L.Callee g h → h.slots = [] →
    (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves
  slotFits : ∀ g ∈ L.P.funcs, ∀ h, L.Callee g h → ∀ p ∈ h.slots, ∃ off,
    (slotLayout h.slots).1.lookup p.1 = some off ∧
      (L.A h).af.slotBase + off + p.2.size ≤ (L.A h).af.frameSize - clobberBytes (L.A h).af.saves
  /-- scope: a call of a function `h` of `P` passes integer arguments in `h`'s parameter
  registers and takes its results from x0.. (those of its defs that are results: the defs past
  them are a `try_call`'s exception payload registers; checked per call site) -/
  callRegs : ∀ g ∈ L.P.funcs, ∀ info h, L.ProgSite g info h →
    ∃ n Lu Ld, info = ⟨.sym n, retPairs Lu, callDefs Ld⟩ ∧ Lu.map (·.2) = regLocs h.sig ∧
      (Ld.map (·.1)).take (sigRets h.sig).length =
        (List.range (min (sigRets h.sig).length Ld.length)).map Reg.x
  /-- scope: a `blr` call site (an indirect call, or a call through the GOT) passes integer
  arguments in the parameter registers of every function of `P` it may enter (`BlrTo`: one its
  function may reach, `MayCall`; at a call through the GOT only the GOT symbol's function, none
  for a base extern) that has as many register parameters, and takes the results its defs hold
  from x0.. (a site with fewer defs than that function's results constrains nothing more; checked
  per site; vacuous without `blr` sites) -/
  blrRegs : ∀ g ∈ L.P.funcs, ∀ info, (L.A g).vcp.CallSite info → (∀ n, info.dest ≠ .sym n) →
    ∃ t Lu Ld, info = ⟨.reg (.vreg t .int), retPairs Lu, callDefs Ld⟩ ∧
      ∀ h ∈ L.P.funcs, L.BlrTo g t h → (regLocs h.sig).length = Lu.length →
        Lu.map (·.2) = regLocs h.sig ∧
        (Ld.map (·.1)).take (sigRets h.sig).length =
          (List.range (min (sigRets h.sig).length Ld.length)).map Reg.x
  /-- layout: the return address of a `blr` is not in the code of a function of `P` it may call
  (`MayCall`), or is after a call instruction of that function's code, not at its entry
  (`RaOk`: functions sharing one copy of code) -/
  raBlr : ∀ g ∈ L.P.funcs, ∀ info, (L.A g).vcp.CallSite info → (∀ n, info.dest ≠ .sym n) →
    ∀ h ∈ L.P.funcs, L.MayCall g h.name → ∀ pc, CallPc (L.A g).fa (L.A g).base pc →
      RaOk (L.A h) pc
  /-- scope of the indirect calls (`call_indirect`, `try_call_indirect`; vacuous without them):
  the base externs keep the symbols and distinct names of `P` and of the base environment have
  distinct addresses (`Clif.IndScope`) -/
  indScope : ∀ g ∈ L.P.funcs, ¬ Clif.IndFree g → Clif.IndScope L.P L.base L.syms
  /-- the functions `g` may reach whose signature one of its indirect calls matches
  (`IndSigMatch`: parameter types and purposes, return types; the whole-program run enters no
  other, `Clif.stepCallIndirect`), or, for a function `g` declares (which the per-function run
  may enter through any pointer to it), whose parameter types one of them has (`IndTyMatch`),
  take their arguments in registers (an `sret` pointer in x8), and an indirect call of `g` with
  their parameter types and as many declared returns has as many ABI returns (`sigRets`: both
  or neither pass an `sret` pointer) -/
  indSig : ∀ g ∈ L.P.funcs, ¬ Clif.IndFree g →
    ∀ h ∈ L.P.funcs, L.MayCall g h.name → ((∃ sig ∈ indSigs g, IndSigMatch sig h) ∨
      (DeclN g h.name ∧ ∃ sig ∈ indSigs g, IndTyMatch sig h)) →
      (∃ bytes, sigParamBytes h.sig = .ok bytes ∧ bytes.length ≤ 8) ∧
      ∀ sig ∈ indSigs g, IndTyMatch sig h → h.sig.returns.length = sig.returns.length →
        (sigRets h.sig).length = (sigRets sig).length
  /-- when no program callee has stack slots (`NeedSlots` fails: the slot-placement oracle is
  not in play), a function of `P` has an outgoing-argument area and one has indirect calls, the
  functions with an address have no stack slots (an indirect call enters no slotted function);
  with `NeedSlots` the runs' allocations are the base's to keep (`baseKeepsAllocs`) -/
  addrSlots : ¬ L.NeedSlots → (∃ g ∈ L.P.funcs, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase ≠ 0) →
    (∃ g ∈ L.P.funcs, ¬ Clif.IndFree g) → ∀ h ∈ L.P.funcs, L.syms h.name ≠ none → h.slots = []
  /-- the link-time address of a function of `P` is no other symbol's -/
  symInj : ∀ h ∈ L.P.funcs, ∀ n, L.Xb.sym h.name 0 = L.Xb.sym n 0 → n = h.name
  /-- the declarations of the program's functions are their definitions' signatures -/
  declSig : ∀ g ∈ L.P.funcs, ∀ e ∈ g.externs.map (·.2), ∀ h, L.P.func? e.name = some h → e.sig = h.sig
  /-- the entry `Args` reads parameter registers -/
  entryRegs : ∀ g ∈ L.P.funcs, ∀ r, (L.A g).vcp.EntryArg r → r ∈ regLocs g.sig
  /-- layout: every function's words fit at its base -/
  fits : ∀ g ∈ L.P.funcs, (L.A g).base.toNat + 4 * (L.A g).fb.words.size ≤ 2 ^ 64
  /-- layout: the code image (`Img`, holding `imgMem`) contains every function's words -/
  imgAddr : ∀ g ∈ L.P.funcs, ∀ a, CodeAddr (Arm.set_program Arm.ArmState.default
    ((L.A g).fb.program (L.A g).base)) a → L.Img a
  imgCode : ∀ g ∈ L.P.funcs, ∀ t : Arm.ArmState, (∀ a, L.Img a → t.mem a = L.imgMem a) →
    ∀ k w, (L.A g).fb.words[k]? = some w →
      Arm.read_mem_bytes 4 ((L.A g).base + BitVec.ofNat 64 (4 * k)) t = w
  /-- the code is outside every activation's world -/
  imgF : ∀ a, L.Img a → L.F a
  /-- layout: the return address of a call is not in the code of a function of `P` that `g`
  calls, or is after a call instruction of that function's code, not at its entry (`RaOk`;
  stated for the callees of `g`'s call sites, not for every function of `P`: the return address
  is in `g`'s own code, so a native recursive callee or a callee sharing `g`'s code
  takes the second case) -/
  raCall : ∀ g ∈ L.P.funcs, ∀ info h, L.ProgSite g info h → ∀ pc, CallPc (L.A g).fa (L.A g).base pc →
    RaOk (L.A h) pc
  raStar : ∀ h ∈ L.P.funcs, ∀ k < (L.A h).fb.words.size,
    L.raStar ≠ (L.A h).base + BitVec.ofNat 64 (4 * k)
  /-- the stack of one call level -/
  depth : ∀ g ∈ L.P.funcs, frameDrop (L.A g).af ≤ L.D
  /-- the base environment: symbols, the contracts of the calls outside `P` (at the program's
  call sites), the CLIF contract of the base externs, TLS -/
  symOk : ∀ n b, L.syms n = some b → L.Xb.sym n 0 = BitVec.ofNat 64 b
  baseOs : ∀ g ∈ L.P.funcs, ∀ info, (L.A g).vcp.CallSite info → L.BaseDest (destOf info) →
    ∀ F K G s0 Pc ctx, CallSoundCtlG F K G s0 Pc (callExec L.Hb) (csem F ctx L.Xb) (.call info) .next
  basePc : ∀ d s, L.BaseDest d → Arm.r .ERR s = .None → Arm.CheckSPAlignment s →
    Arm.r .PC (L.Hb.call d s) = Arm.r .PC s + 4
  baseExt : ∀ d uses w outs w', L.BaseDest d → L.Xb.call d uses w = some (outs, w') →
    Arm.r .ERR w = .None → Arm.r .ERR w' = .None ∧ w'.program = w.program
  baseX : ∀ g ∈ L.P.funcs, ∀ F slotOff out c, XCallsOk L.base
    ((g.externs.map (·.2)).filter fun e => (L.P.func? e.name).isNone)
    (RelW ⟨F, L.syms, slotOff, out⟩ g c) L.Xb
  /-- the indirect calls of `g` that reach an extern outside `P`, whatever the call-site
  signature (`sigOf` erased: the linked environment knows only the signatures of `P`'s
  functions, `Clif.linkEnvN`; vacuous without indirect calls) -/
  baseXI : ∀ g ∈ L.P.funcs, ∀ F slotOff out c, XCallsIndOk { L.base with sigOf := fun _ => none }
    (indSigs g) (RelW ⟨F, L.syms, slotOff, out⟩ g c) L.Xb
  baseTls : ∀ g ∈ L.P.funcs, hasTls g = true → ∀ F K, TlsOk F K L.Xb L.Hb
  /-- the results of a `try_call` of an extern outside `P` (normal return; vacuous without such
  `try_call`s) -/
  baseTry : ∀ g ∈ L.P.funcs, ∀ F, CalleeTryOk F L.Xb L.Hb
    fun info ti => (L.A g).vcp.TrySite info ti ∧ L.BaseDest (destOf info)
  /-- **non-interference of the base externs** (needed only when a program callee has an
  outgoing-argument area or a slot region): a returning call of an extern outside `P`, pinned to
  its CLIF call, from two worlds that agree outside `Z ⊇ F`, related to the same CLIF memory, with
  the same stack pointer and the same argument bytes, gives the same results and worlds that agree
  outside `Z` -/
  baseNI : L.NeedNI → ∀ g ∈ L.P.funcs, ∀ F c, XNI F L.syms (g.externs.map (·.2)) (indSigs g) c
    (fun n sig vals cm => L.P.func? n = none ∧
      CallLg L.base (g.externs.map (·.2)) (indSigs g) n sig vals cm) L.Xb
  /-- the TLSDESC flags do not depend on the world outside `F` (needed only when a program
  callee has an outgoing-argument area) -/
  baseTlsNI : L.NeedNI → ∀ F, XTls F L.Xb
  /-- the base externs keep the slot-placement oracle and create no allocation (needed only when
  a program callee has stack slots) -/
  baseKeepsPlace : L.NeedSlots → Clif.EnvKeepsPlace L.base
  baseKeepsAllocs : L.NeedSlots → Clif.EnvKeepsAllocs L.base

/-- **The machine side of an activation of `g` at depth `M`** entered in `s` with body-entry
world `w₀`: the ABI entry of a call (the return address may be in `g`'s code), the stack (frame and the callees' budget `κ M g`, `Budget`), the addresses `G` it
keeps (outside its stack; containing the code image, which `s` holds), the addresses outside
its world are `F`, and `w₀` agrees with `s`. -/
structure MachEntry (κ : Nat → Clif.Function → Nat) (M : Nat) (g : Clif.Function) (F G : BitVec 64 → Prop) (ra : BitVec 64)
    (s w₀ : Arm.ArmState) : Prop where
  abi : AbiCall (L.A g).fb (L.A g).base ra s
  stack : StackAvail (κ M g) (L.A g).af s
  gfree : ∀ a, G a → ¬ StackBelow (frameDrop (L.A g).af + κ M g) (spv s) a
  hF : frameWG (κ M g) (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase
    (RAFrame.compute (L.A g).vcp (L.A g).rf).size (L.A g).af G s = F
  imgG : ∀ a, L.Img a → G a
  imgS : ∀ a, L.Img a → s.mem a = L.imgMem a
  body : BodyEntryW F (L.A g).vcp.EntryArg (L.A g).af s w₀

/-- **The world side of an activation of `g` at depth `M`**: the CLIF entry state on `vals`
related to the body-entry world `w₀` (`RelW` with the body's `sp`), the arguments where the body
reads them, and the callees' dead stack below the body's `sp` fits and lies outside the world
and the code. -/
structure WorldEntry (κ : Nat → Clif.Function → Nat) (M : Nat) (g : Clif.Function) (F : BitVec 64 → Prop) (vals : List Clif.Val)
    (cs : Clif.State) (w₀ : Arm.ArmState) : Prop where
  clif : ClifEntry g vals cs
  rel : RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
    g (spv w₀) cs.frame.slots cs.mem w₀
  args : ArgsAtEntry F g.sig vals w₀
  room : κ M g ≤ (spv w₀).toNat
  dead : ∀ a, StackBelow (κ M g) (spv w₀) a → F a ∧ ¬ L.Img a
  align : (spv w₀).toNat % 16 = 0
  img : ∀ a, L.Img a → F a
  place : L.NeedSlots → L.PlaceAt cs.mem (spv w₀)

/-- **The linking statement at depth `M`**: for every function `g` of `P` and every world-side
activation (addresses `F` outside its world) whose run of the program without functions
(`P.bare`: every program callee, `g` included, an atomic whole-program run of at most `M` steps)
returns, one VCode outcome that every machine-side activation at depth `M`
realises, and (when the linking needs non-interference, `NeedNI`) that every machine-side
activation entered with a body-entry world related to the same CLIF entry, agreeing outside
`F ∪ D` (with the same argument registers and stack-passed argument bytes), realises up to
`F ∪ D`; no state of the run before the return but the entry is at an address after a call of
`g`'s code with the entry `sp` (`PostTrace`). -/
def Thm (κ : Nat → Clif.Function → Nat) (M : Nat) : Prop :=
  ∀ g ∈ L.P.funcs, ∀ (F : BitVec 64 → Prop) (vals : List Clif.Val) (cs : Clif.State)
    (w₀ : Arm.ArmState) (fuel : Nat)
    (rvals : List Clif.Val) (cm' : Clif.Mem), L.WorldEntry κ M g F vals cs w₀ →
    Clif.runLoop (L.envR M g) L.P.bare fuel cs = .returned rvals cm' →
    ∃ (us : List (Reg × Reg)) (outs : List CV) (wf : Arm.ArmState),
      RetPins rvals us ∧ us.length = outs.length ∧
      PrefixHold rvals outs ∧ MemRel F L.syms cm' wf ∧ (L.A g).vc.RetsSite us ∧
      (∀ G ra s, L.MachEntry κ M g F G ra s w₀ →
        ∃ n, ActRet ra F G us outs wf s (runX (L.mach M g) n s) ∧
          PostTrace (L.A g).fa (L.A g).af (L.A g).base (L.mach M g) s n) ∧
      (L.NeedNI → ∀ (D : BitVec 64 → Prop) (w₀' : Arm.ArmState),
        RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
          g (spv w₀) cs.frame.slots cs.mem w₀' →
        SameWorld (fun a => F a ∨ D a) w₀ w₀' →
        (∀ r v, (ArgLoc.reg r, v) ∈ (locsOf g.sig).zip vals → regVal w₀' r = regVal w₀ r) →
        (∀ off v, (ArgLoc.stack off, v) ∈ (locsOf g.sig).zip vals → ∀ k < v.ty.bytes,
          w₀'.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k) =
            w₀.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k)) →
        ∀ G ra s, L.MachEntry κ M g F G ra s w₀' →
          ∃ n, ActRet ra (fun a => F a ∨ D a) G us outs wf s (runX (L.mach M g) n s) ∧
            PostTrace (L.A g).fa (L.A g).af (L.A g).base (L.mach M g) s n)

end LinkSys

/-! ## The callee's body-entry world, the canonical call state -/

/-- The flags after the prologue's stack probes (`probeFlag`, #581) written into `v`. -/
def probeFlags (af : AFunc) (u v : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.FLAG .N) (probeFlag af u .N) (Arm.w (.FLAG .Z) (probeFlag af u .Z)
    (Arm.w (.FLAG .C) (probeFlag af u .C) (Arm.w (.FLAG .V) (probeFlag af u .V) v)))

theorem r_probeFlags (af : AFunc) (u v : Arm.ArmState) {f : Arm.StateField} (hfl : ∀ fl, f ≠ .FLAG fl) :
    Arm.r f (probeFlags af u v) = Arm.r f v := by
  simp only [probeFlags]
  rw [Arm.r_of_w_different (hfl _), Arm.r_of_w_different (hfl _), Arm.r_of_w_different (hfl _),
    Arm.r_of_w_different (hfl _)]

theorem flag_probeFlags (af : AFunc) (u v : Arm.ArmState) (fl : Arm.PFlag) :
    Arm.r (.FLAG fl) (probeFlags af u v) = probeFlag af u fl := by
  cases fl <;> simp [probeFlags, Arm.r_of_w_same, Arm.r_of_w_different]

/-- The body-entry world of an activation entered in `u` that agrees with `u` (`BodyEntry`):
`sp` lowered by the frame, the frame pointer set, the flags as the prologue's stack-probe loop
leaves them (`probeFlag`, #581; the flags of `u` for a function without the loop), and the bytes
the prologue's stack probes zero (`probeMem`, #581; the memory of `u` for a function without
probes). -/
def bodyOf (af : AFunc) (u : Arm.ArmState) : Arm.ArmState :=
  setMem (probeFlags af u (Arm.w (.GPR 29#5) (if af.frame then spv u - 16#64 else xreg 29 u)
    (Arm.w (.GPR 31#5) (spv u - BitVec.ofNat 64 (frameDrop af)) u))) (probeMem af u)

theorem spv_bodyOf (af : AFunc) (u : Arm.ArmState) :
    spv (bodyOf af u) = spv u - BitVec.ofNat 64 (frameDrop af) := by
  simp only [bodyOf, spv]
  rw [r_setMem, r_probeFlags _ _ _ (by intro _ h; cases h), Arm.r_of_w_different (by simp),
    Arm.r_of_w_same]

theorem x29_bodyOf (af : AFunc) (u : Arm.ArmState) :
    xreg 29 (bodyOf af u) = if af.frame then spv u - 16#64 else xreg 29 u := by
  simp only [bodyOf, xreg]
  rw [r_setMem, r_probeFlags _ _ _ (by intro _ h; cases h)]
  exact Arm.r_of_w_same

/-- A field other than x29, `sp` and the flags at body entry is the entry's. (#581: `hfl` is new:
the body-entry world now has the flags of the stack-probe loop, `r_bodyOf_probeR`.) -/
theorem r_bodyOf (af : AFunc) (u : Arm.ArmState) {f : Arm.StateField} (h29 : f ≠ .GPR 29#5)
    (h31 : f ≠ .GPR 31#5) (hfl : ∀ fl, f ≠ .FLAG fl := by intro _ h; cases h) :
    Arm.r f (bodyOf af u) = Arm.r f u := by
  simp only [bodyOf]
  rw [r_setMem, r_probeFlags _ _ _ hfl, Arm.r_of_w_different h29, Arm.r_of_w_different h31]

/-- **A field other than x29 and `sp` at body entry** is the field after the prologue's stack
probes (`probeR`: the flags of the probe loop, #581, every other field the entry's). -/
theorem r_bodyOf_probeR (af : AFunc) (u : Arm.ArmState) {f : Arm.StateField} (h29 : f ≠ .GPR 29#5)
    (h31 : f ≠ .GPR 31#5) : Arm.r f (bodyOf af u) = probeR af u f := by
  by_cases hf : ∃ fl, f = .FLAG fl
  · obtain ⟨fl, rfl⟩ := hf
    simp only [bodyOf]
    rw [r_setMem, flag_probeFlags, probeR_flag]
  · have hfl : ∀ fl, f ≠ .FLAG fl := fun fl e => hf ⟨fl, e⟩
    rw [r_bodyOf af u h29 h31 hfl, probeR_of_ne hfl]

/-- The body-entry memory: the entry memory after the stack probes (#581). -/
@[simp] theorem mem_bodyOf (af : AFunc) (u : Arm.ArmState) : (bodyOf af u).mem = probeMem af u :=
  rfl

@[simp] theorem program_bodyOf (af : AFunc) (u : Arm.ArmState) :
    (bodyOf af u).program = u.program := by
  simp only [bodyOf, probeFlags, program_setMem, Arm.w_program]

/-- A byte the stack probes do not zero is the entry memory's. -/
theorem mem_bodyOf_of_not {af : AFunc} {u : Arm.ArmState} {a : BitVec 64}
    (h : probeHit af (spv u) a = false) : (bodyOf af u).mem a = u.mem a :=
  probeMem_of_not h

/-- Two entries with the same `sp` and the same byte at `a` have the same byte at `a` after the
stack probes. -/
theorem probeMem_congr {af : AFunc} {u t : Arm.ArmState} {a : BitVec 64} (hsp : spv u = spv t)
    (h : u.mem a = t.mem a) : probeMem af u a = probeMem af t a := by
  simp only [probeMem, hsp, h]

/-- The probed bytes lie in the frame and a budget `K` below it that covers `probeBelow`. -/
theorem probeHit_dead {af : AFunc} {K : Nat} {sp a : BitVec 64} (hpb : probeBelow af ≤ K)
    (hr : frameDrop af + K ≤ sp.toNat) (h : probeHit af sp a = true) :
    StackBelow (frameDrop af + K) sp a := by
  have hb := probeHit_below (by omega) h
  exact ⟨hb.1, by have := hb.2; omega⟩

/-- A byte outside `F` is not probed when `F` holds the frame and a budget covering the probes. -/
theorem probeHit_of_notF {af : AFunc} {K : Nat} {sp a : BitVec 64} {F : BitVec 64 → Prop}
    (hpb : probeBelow af ≤ K) (hr : frameDrop af + K ≤ sp.toNat)
    (hF : ∀ a, StackBelow (frameDrop af + K) sp a → F a) (ha : ¬ F a) : probeHit af sp a = false := by
  cases hp : probeHit af sp a
  · rfl
  · exact absurd (hF a (probeHit_dead hpb hr hp)) ha

theorem argReg_ne29 {r : Reg} (hr : r.isArgReg = true) {f : Arm.StateField} (hf : r.field = some f) :
    f ≠ .GPR 29#5 ∧ f ≠ .GPR 31#5 ∧ f ≠ .GPR 30#5 ∧ f ≠ .PC := by
  cases r with
  | x n =>
    simp only [Reg.isArgReg, decide_eq_true_eq] at hr
    simp only [Reg.field, Option.some.injEq] at hf
    subst hf
    have h : ∀ m, 8 < m → m < 32 → Arm.StateField.GPR (rnum n) ≠ .GPR (BitVec.ofNat 5 m) :=
      fun m h1 h2 e => rnum_ne (a := n) (b := m) (by omega) h2 (by omega) (Arm.StateField.GPR.inj e)
    exact ⟨h 29 (by omega) (by omega), h 31 (by omega) (by omega), h 30 (by omega) (by omega),
      by simp⟩
  | v n =>
    simp only [Reg.field, Option.some.injEq] at hf
    subst hf
    simp
  | _ => simp [Reg.isArgReg] at hr

theorem regVal_eq_of_field {s t : Arm.ArmState} {r : Reg} (hr : r.isArgReg = true)
    (h : ∀ f, r.field = some f → Arm.r f s = Arm.r f t) : regVal s r = regVal t r := by
  cases r with
  | x n => simp only [regVal]; rw [h _ rfl]
  | v n => simp only [regVal]; rw [h _ rfl]
  | _ => simp [Reg.isArgReg] at hr

theorem argReg_ne_flag {r : Reg} (hr : r.isArgReg = true) {f : Arm.StateField}
    (hf : r.field = some f) : ∀ fl, f ≠ .FLAG fl := by
  intro fl e
  subst e
  cases r with
  | x n => simp [Reg.field] at hf
  | v n => simp [Reg.field] at hf
  | _ => simp [Reg.isArgReg] at hr

theorem regVal_bodyOf (af : AFunc) (u : Arm.ArmState) {r : Reg} (hr : r.isArgReg = true) :
    regVal (bodyOf af u) r = regVal u r :=
  regVal_eq_of_field hr fun f hf =>
    r_bodyOf af u (argReg_ne29 hr hf).1 (argReg_ne29 hr hf).2.1 (argReg_ne_flag hr hf)

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem r_canon {g : Clif.Function} (hg : ∀ r ∈ regLocs g.sig, r.isArgReg = true) (uses : List CV)
    (w : Arm.ArmState) {f : Arm.StateField} (hf : ¬ Masked f) :
    Arm.r f (L.canon g uses w) = Arm.r f w := by
  simp only [canon]
  rw [Arm.r_of_w_different (by rintro rfl; exact hf trivial), placeArgs_r _ _ _ hg f hf, r_withImg]

theorem mem_canon (g : Clif.Function) (uses : List CV) (w : Arm.ArmState) :
    (L.canon g uses w).mem = (L.withImg w).mem := by
  simp only [canon]
  exact Arm.mem_w_of_mem_eq (placeArgs_mem _ _ _) _ _

theorem program_canon (g : Clif.Function) (uses : List CV) (w : Arm.ArmState) :
    (L.canon g uses w).program = w.program := by
  simp only [canon, Arm.w_program, placeArgs_program, program_withImg]

theorem regVal_canon (g : Clif.Function) (uses : List CV) (w : Arm.ArmState) {r : Reg}
    (hr : r.isArgReg = true) :
    regVal (L.canon g uses w) r = regVal (placeArgs (regLocs g.sig) uses (L.withImg w)) r :=
  regVal_eq_of_field hr fun f hf => by
    simp only [canon]; rw [Arm.r_of_w_different (argReg_ne29 hr hf).2.2.2]

/-- A state from which a call of `g` (arguments `uses`, caller's world `w`) behaves as from the
canonical one: the same world, the code image, the same parameter registers, a return address
outside `g`'s code or after one of its calls (`RaOk`). -/
structure CallerOk (F : BitVec 64 → Prop) (g : Clif.Function) (uses : List CV) (w t : Arm.ArmState) :
    Prop where
  world : SameWorld F t w
  img : ∀ a, L.Img a → t.mem a = L.imgMem a
  regs : ∀ r ∈ regLocs g.sig, regVal t r = regVal (L.canon g uses w) r
  ra : RaOk (L.A g) (Arm.r .PC t)

theorem callerOk_canon (hL : L.Ok) {g : Clif.Function} (hg : g ∈ L.P.funcs) {F : BitVec 64 → Prop}
    (himgF : ∀ a, L.Img a → F a) (uses : List CV)
    (w : Arm.ArmState) : L.CallerOk F g uses w (L.canon g uses w) := by
  have harg := (hL.argRegs g hg).2.1
  refine ⟨⟨fun f hf => L.r_canon harg uses w hf, fun a ha => ?_, L.program_canon g uses w⟩,
    fun a ha => ?_, fun _ _ => rfl, .inl fun k hk => ?_⟩
  · rw [L.mem_canon, mem_withImg, if_neg (fun hi => ha (himgF a hi))]
  · rw [L.mem_canon, mem_withImg, if_pos ha]
  · simp only [canon, Arm.r_of_w_same, BitVec.sub_add_cancel]
    exact hL.raStar g hg k hk

end LinkSys

/-! ## A call of a program function -/

/-- A register-located parameter at position `i` of a signature's locations is at some position
`j` of the register locations (`regLocs`) and of the register-passed values (`regArgVals`). -/
theorem reg_zip : ∀ (ls : List ArgLoc) (vs : List Clif.Val) {i : Nat} {r : Reg} {v : Clif.Val},
    (ls.zip vs)[i]? = some (.reg r, v) → ∃ j : Nat,
      (ls.filterMap fun l => match l with | .reg r => some r | .stack _ => none)[j]? = some r ∧
      ((ls.zip vs).filterMap fun q => match q.1 with | .reg _ => some q.2 | .stack _ => none)[j]? =
        some v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | l :: ls, v0 :: vs, i, r, v, h => by
    cases i with
    | zero =>
      simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by simp⟩
    | succ i =>
      simp only [List.zip_cons_cons, List.getElem?_cons_succ] at h
      obtain ⟨j, h1, h2⟩ := reg_zip ls vs h
      cases l with
      | reg r0 =>
        refine ⟨j + 1, ?_, ?_⟩
        · simpa [List.filterMap_cons] using h1
        · simpa [List.filterMap_cons, List.zip_cons_cons] using h2
      | stack o =>
        refine ⟨j, ?_, ?_⟩
        · simpa [List.filterMap_cons] using h1
        · simpa [List.filterMap_cons, List.zip_cons_cons] using h2

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

/-- The body-entry world of the canonical call agrees with a compatible caller's callee entry. -/
theorem bodyEntryW_compat (hL : L.Ok) {h : Clif.Function} (hh : h ∈ L.P.funcs) {F : BitVec 64 → Prop}
    (himgF : ∀ a, L.Img a → F a) {uses : List CV}
    {w t : Arm.ArmState} (ht : L.CallerOk F h uses w t) :
    BodyEntryW F (L.A h).vcp.EntryArg (L.A h).af (enterAt (L.A h) t)
      (bodyOf (L.A h).af (enterAt (L.A h) (L.canon h uses w))) := by
  have harg := (hL.argRegs h hh).2.1
  have hc := L.callerOk_canon hL hh himgF uses w
  have hsp : spv (enterAt (L.A h) (L.canon h uses w)) = spv (enterAt (L.A h) t) := by
    rw [spv_enterAt, spv_enterAt]; simp only [spv]
    rw [hc.world.1 _ (by simp [Masked]), ht.world.1 _ (by simp [Masked])]
  have h29 : xreg 29 (enterAt (L.A h) (L.canon h uses w)) = xreg 29 (enterAt (L.A h) t) := by
    simp only [xreg]
    rw [r_enterAt _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
      hc.world.1 _ (by simp [Masked]), ht.world.1 _ (by simp [Masked])]
  refine ⟨by rw [spv_bodyOf, hsp], by rw [x29_bodyOf, hsp, h29], fun r hr => ?_, fun f hf h29' h31 => ?_,
    fun a ha => ?_, by simp⟩
  · have hra := harg r (hL.entryRegs h hh r hr)
    rw [regVal_bodyOf _ _ hra, regVal_enterAt _ _ hra, regVal_enterAt _ _ hra,
      ht.regs r (hL.entryRegs h hh r hr)]
  · have hpc : f ≠ .PC := by rintro rfl; exact hf trivial
    have h30 : f ≠ .GPR 30#5 := by rintro rfl; exact hf (by simp [Masked])
    rw [r_bodyOf_probeR _ _ h29' h31]; refine probeR_congr ?_; rw [r_enterAt _ _ hpc h30, r_enterAt _ _ hpc h30,
      hc.world.1 f hf, ht.world.1 f hf]
  · rw [mem_bodyOf]
    exact probeMem_congr hsp (by rw [mem_enterAt, mem_enterAt, hc.world.2.1 a ha, ht.world.2.1 a ha])

end LinkSys

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem frameSize_mod (hL : L.Ok) {h : Clif.Function} (hh : h ∈ L.P.funcs) :
    (L.A h).af.frameSize % 16 = 0 := by
  rw [(lowerRFunc_ok (hL.compiled h hh).alloc).1.1]
  have h1 := compute_saveBase (L.A h).vcp (L.A h).rf
  have h2 := clobberBytes_mod (L.A h).rf.saved
  omega

theorem frameDrop_eq (hL : L.Ok) {h : Clif.Function} (hh : h ∈ L.P.funcs) :
    frameDrop (L.A h).af = (L.A h).af.frameSize + 16 := by
  simp [frameDrop, lowerRFunc_frame (hL.compiled h hh).alloc]

theorem lookup_map_some {α β γ : Type} [BEq α] [LawfulBEq α] {f : α × β → γ} :
    ∀ {l : List (α × β)} {a : α} {c : γ}, (l.map fun p => (p.1, f p)).lookup a = some c →
      ∃ p ∈ l, p.1 = a ∧ c = f p
  | [], _, _, h => by simp at h
  | q :: l, a, c, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    · rename_i he
      cases h
      exact ⟨q, List.mem_cons_self .., (beq_iff_eq.mp he).symm, rfl⟩
    · obtain ⟨p, hp, h1, h2⟩ := lookup_map_some h
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → b ∈ l.map (·.2)
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- Without program callees with stack slots, the functions a function of `P` declares have
none. -/
theorem slotFree (hns : ¬ L.NeedSlots) : ∀ g ∈ L.P.funcs, ∀ fn e h, g.extern? fn = some e →
    L.P.func? e.name = some h → h.slots = [] :=
  fun g hg _ e h he hf => Classical.byContradiction fun hne =>
    hns ⟨g, hg, h, .inr (.inl ⟨e, mem_of_lookup he, hf⟩), hne⟩

/-- **The entry state of a callee** `h` from a memory `cm` whose slot-placement oracle has the
stack pointer `c` (or of a callee without slots): its slots placed in its frame below `c` (`sp`:
`c` minus its frame drop), the memory `cm`'s with the slots allocated uninitialised, the oracle at
`sp`. -/
theorem initState_mem {h : Clif.Function} {n : String} (hpf : L.P.func? n = some h)
    {vals : List Clif.Val} {cm : Clif.Mem} {cs : Clif.State}
    (hinit : Clif.initState L.P n vals cm = .ok cs) {c : BitVec 64}
    (hc : h.slots = [] ∨ L.PlaceAt cm c) :
    cs.frame.slots = h.slots.map (fun p => (p.1,
      (c - BitVec.ofNat 64 (frameDrop (L.A h).af)).toNat +
        ((L.A h).af.slotBase + ((slotLayout h.slots).1.lookup p.1).getD 0))) ∧
    cs.mem.symbols = cm.symbols ∧
    (∀ x ∈ cs.mem.allocs, x ∈ cm.allocs ∨ ∃ p ∈ h.slots,
      x = ⟨(c - BitVec.ofNat 64 (frameDrop (L.A h).af)).toNat +
        ((L.A h).af.slotBase + ((slotLayout h.slots).1.lookup p.1).getD 0), p.2.size, false⟩) ∧
    (∀ a b, cs.mem.bytes a = some b → cm.bytes a = some b ∧ ∀ p ∈ h.slots,
      ¬ ((c - BitVec.ofNat 64 (frameDrop (L.A h).af)).toNat +
          ((L.A h).af.slotBase + ((slotLayout h.slots).1.lookup p.1).getD 0) ≤ a ∧
        a < (c - BitVec.ofNat 64 (frameDrop (L.A h).af)).toNat +
          ((L.A h).af.slotBase + ((slotLayout h.slots).1.lookup p.1).getD 0) + p.2.size)) ∧
    (L.PlaceAt cm c → L.PlaceAt cs.mem (c - BitVec.ofNat 64 (frameDrop (L.A h).af))) := by
  obtain ⟨hh, rfl⟩ := Clif.Program.func?_some hpf
  simp only [Clif.initState, hpf, Clif.Res.ofOption_some, Clif.Res.ok_bind] at hinit
  cases he : Clif.enterFunc h vals cm with
  | trap => rw [he] at hinit; cases hinit
  | stuck => rw [he] at hinit; cases hinit
  | ok r =>
    obtain ⟨fr, mem'⟩ := r
    rw [he] at hinit
    simp only [Clif.Res.ok_bind, Clif.Res.pure_eq, Clif.Res.ok.injEq] at hinit
    subst hinit
    obtain ⟨_, _, _, _, _, _, hal, -⟩ := Opt.enterFunc_ok he
    simp only
    by_cases hP : L.PlaceAt cm c
    · obtain ⟨sps, hcp⟩ := hP
      let sp := c - BitVec.ofNat 64 (frameDrop (L.A h).af)
      let off : Clif.SlotId → Nat :=
        fun id => (L.A h).af.slotBase + ((slotLayout h.slots).1.lookup id).getD 0
      let acc : List (Clif.SlotId × Nat) × Clif.Mem :=
        ([], { cm with place := some ⟨sp :: c :: sps, L.frames, none⟩ })
      have hfr : L.frames h.name = some (frameDrop (L.A h).af, off) := by simp [frames, hpf, off]
      have e : Clif.enterSlots h cm = h.slots.foldl (Clif.placeStep sp off) acc := by
        simp only [Clif.enterSlots, hcp, hfr, List.headD]
        rfl
      rw [e, Prod.mk.injEq] at hal
      obtain ⟨hs1, hs2⟩ := hal
      obtain ⟨h1, h2, h3, h4⟩ := Clif.placeSlots_spec sp off h.slots acc
      have h5 : (h.slots.foldl (Clif.placeStep sp off) acc).2.place = acc.2.place :=
        (Clif.placeSlots_facts sp off h.slots acc).1
      rw [hs1] at h1
      rw [hs2] at h2 h3 h4 h5
      exact ⟨h1.trans (List.nil_append _), h2, h3, h4, fun _ => ⟨c :: sps, h5⟩⟩
    · have hs := hc.resolve_right hP
      obtain ⟨pl, hpl⟩ := enterSlots_nil hs cm
      rw [hpl, Prod.mk.injEq] at hal
      obtain ⟨hs1, rfl⟩ := hal
      refine ⟨by rw [← hs1, hs]; rfl, rfl, fun x hx => .inl hx, fun a b hb => ⟨hb, ?_⟩,
        fun h' => absurd h' hP⟩
      rw [hs]; intro p hp; cases hp

/-- **A call of a function `h` of `P`** at depth `M` (its callee run at depth `M`, `crun M`,
returns) from a world `w` with room for the callee's stack: one VCode outcome of `h`, which the
linked machine's call realises from every caller state compatible with `w` (`CallerOk`), in
particular from the canonical one. The callee's budget holds its stack probes (`hpb`, #581: they
write up to `probeBelow` bytes below its frame, so without it the callee's `StackAvail` fails). -/
theorem progCall (hL : L.Ok) [hR : L.CrunOk] {M : Nat} (hM : 0 < M) (ih : L.Thm κ (M - 1)) {n : String}
    {h : Clif.Function} (hpf : L.P.func? n = some h) (hcal : ∃ g ∈ L.P.funcs, L.Callee g h)
    (hib : ((RAFrame.compute (L.A h).vcp (L.A h).rf).intBase = 0 ∧
      (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves) ∨ L.NeedNI)
    {F : BitVec 64 → Prop} (himgF : ∀ a, L.Img a → F a)
    {uses : List CV} {w : Arm.ArmState} (herr : Arm.r .ERR w = .None)
    (hal : (spv w).toNat % 16 = 0)
    (hroom : frameDrop (L.A h).af + κ (M - 1) h ≤ (spv w).toNat)
    (hdead : ∀ a, StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a → F a ∧ ¬ L.Img a)
    (hpb : probeBelow (L.A h).af ≤ κ (M - 1) h)
    {vals : List Clif.Val} {cm : Clif.Mem} {cs : Clif.State} {rvals : List Clif.Val}
    {cm' : Clif.Mem} (hmr : MemRel F L.syms cm w) (hargs : ArgsAt h.sig vals uses w)
    (hsav : StackArgsAvoid F h.sig vals w) (hpl : L.NeedSlots → L.PlaceAt cm (spv w))
    (hinit : Clif.initState L.P n vals cm = .ok cs)
    (hrun : L.crun M cs = .returned rvals cm') :
    ∃ (us : List (Reg × Reg)) (outs : List CV) (wf : Arm.ArmState),
      RetPins rvals us ∧ us.length = outs.length ∧
      PrefixHold rvals outs ∧ MemRel F L.syms cm' wf ∧ (L.A h).vc.RetsSite us ∧
      (∀ t, L.CallerOk F h uses w t → ∃ k,
        L.pcall M h t =
          Arm.set_program (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) t.program ∧
        ActRet (Arm.r .PC t + 4) F
          (fun a => F a ∧ ¬ StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a)
          us outs wf (enterAt (L.A h) t) (runX (L.mach (M - 1) h) k (enterAt (L.A h) t))) ∧
      (L.NeedNI → ∀ (Z : BitVec 64 → Prop) (t : Arm.ArmState), (∀ a, F a → Z a) →
        SameWorld Z t w → (∀ a, L.Img a → t.mem a = L.imgMem a) →
        (∀ r ∈ regLocs h.sig, regVal t r = regVal (L.canon h uses w) r) →
        RaOk (L.A h) (Arm.r .PC t) →
        MemRel F L.syms cm t →
        (∀ off v, (ArgLoc.stack off, v) ∈ (locsOf h.sig).zip vals → ∀ k < v.ty.bytes,
          t.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
            w.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) → ∃ k,
        L.pcall M h t =
          Arm.set_program (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) t.program ∧
        ActRet (Arm.r .PC t + 4) Z
          (fun a => F a ∧ ¬ StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a)
          us outs wf (enterAt (L.A h) t) (runX (L.mach (M - 1) h) k (enterAt (L.A h) t))) := by
  obtain ⟨hh, hname⟩ := Clif.Program.func?_some hpf
  subst hname
  have hc := hL.compiled h hh
  have hfr := lowerRFunc_frame hc.alloc
  have hdrop := L.frameDrop_eq hL hh
  have hfs := L.frameSize_mod hL hh
  obtain ⟨hnd, harg, hwid⟩ := hL.argRegs h hh
  have hsl0 : ¬ L.NeedSlots → h.slots = [] := fun hn => Classical.byContradiction fun hne => by
    obtain ⟨g, hg, hcg⟩ := hcal
    exact hn ⟨g, hg, h, hcg, hne⟩
  have hcase : h.slots = [] ∨ L.PlaceAt cm (spv w) := by
    by_cases hN : L.NeedSlots
    · exact .inr (hpl hN)
    · exact .inl (hsl0 hN)
  obtain ⟨hsl', hsym', hal', hby', hpl'⟩ := L.initState_mem hpf hinit hcase
  have hslotB : (L.A h).af.slotBase = (RAFrame.compute (L.A h).vcp (L.A h).rf).size :=
    (lowerRFunc_ok hc.alloc).1.2.1
  have hsz_le := size_le_frameSize hc.alloc
  have hfits : ∀ p ∈ h.slots, ∃ off, (slotLayout h.slots).1.lookup p.1 = some off ∧
      (L.A h).af.slotBase + off + p.2.size ≤ (L.A h).af.frameSize - clobberBytes (L.A h).af.saves := by
    obtain ⟨g, hg, hcg⟩ := hcal
    exact hL.slotFits g hg h hcg
  have hce : ClifEntry h vals cs := clifEntry_initState hpf hinit
  -- the run of the program without functions (program callees: the callee runs one level down)
  obtain ⟨m, hm⟩ := hR.link M hM h hh cs (runInv_entry hh hce)
    (runInv_entry (by simp [Clif.Program.only]) hce) (fun _ => hsym'.trans hmr.symbols)
    (L.envR (M - 1) h) rfl rfl (fun _ hn => L.envR_of (.inl hn)) (L.envR_link hL.names)
    (by rw [hrun]; intro _ e; cases e) (by rw [hrun]; intro e; cases e)
  rw [hrun] at hm
  obtain ⟨Nr, hrunN⟩ := hR.runs M cs _ hrun (.inl ⟨_, _, rfl⟩)
  -- the canonical state and the shared body-entry world
  let cn := L.canon h uses w
  let w₀ := bodyOf (L.A h).af (enterAt (L.A h) cn)
  have hcOk := L.callerOk_canon hL hh himgF uses w
  have hsp0 : spv cn = spv w := hcOk.world.1 _ (by simp [Masked])
  have hspw₀ : spv w₀ = spv w - BitVec.ofNat 64 (frameDrop (L.A h).af) := by
    rw [spv_bodyOf, spv_enterAt, hsp0]
  -- the callee's stack probes zero only bytes of its frame and of its budget, inside `F` (#581)
  have hnpw : ∀ u : Arm.ArmState, spv u = spv w → ∀ a, ¬ F a →
      probeHit (L.A h).af (spv (enterAt (L.A h) u)) a = false := fun u hu a ha => by
    rw [spv_enterAt, hu]; exact probeHit_of_notF hpb hroom (fun a hb => (hdead a hb).1) ha
  obtain ⟨-, -, hB⟩ := off_toNat 0 (spv w) (frameDrop (L.A h).af) (by omega)
  -- the callee's outgoing area (in the caller's dead stack) is outside the callee's `F`
  let ib := (RAFrame.compute (L.A h).vcp (L.A h).rf).intBase
  let spb := spv w - BitVec.ofNat 64 (frameDrop (L.A h).af)
  let sz := (RAFrame.compute (L.A h).vcp (L.A h).rf).size
  let Fh : BitVec 64 → Prop := fun a =>
    F a ∧ ¬ OutAt ib spb a ∧ ¬ SlotAt sz ((L.A h).af.frameSize - clobberBytes (L.A h).af.saves) spb a
  have hib_le : ib ≤ sz := intBase_le_size _ _
  have hspb : spb.toNat = (spv w).toNat - frameDrop (L.A h).af := hB
  have hlt := (spv w).isLt
  have hout_reg : ∀ a, OutAt ib spb a →
      StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a := by
    intro a ⟨h1, h2⟩
    rw [hspb] at h1 h2
    exact ⟨by omega, by omega⟩
  have hout_F : ∀ a, OutAt ib spb a → F a ∧ ¬ L.Img a := fun a ha => hdead a (hout_reg a ha)
  -- the callee's slot region (in the caller's dead stack) is outside the callee's `F`
  have hslot_reg : ∀ a, SlotAt sz ((L.A h).af.frameSize - clobberBytes (L.A h).af.saves) spb a →
      StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a := by
    intro a ⟨h1, h2⟩
    rw [hspb] at h1 h2
    exact ⟨by omega, by omega⟩
  have hslot_F : ∀ a, SlotAt sz ((L.A h).af.frameSize - clobberBytes (L.A h).af.saves) spb a → F a ∧ ¬ L.Img a :=
    fun a ha => hdead a (hslot_reg a ha)
  have hspb_add : ∀ j < ib, OutAt ib spb (spb + BitVec.ofNat 64 j) := by
    intro j hj
    have e : (spb + BitVec.ofNat 64 j).toNat = spb.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), hspb]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, by omega⟩
  have hOut : ∀ (u : Arm.ArmState), spv u = spb →
      (∀ a n, cs.mem.valid a n = true → ∀ k < n, ¬ OutAt ib spb (BitVec.ofNat 64 (a + k))) →
      OutRel Fh ib cs.mem u := by
    intro u hu hv
    refine ⟨by omega, fun j hj hfh => hfh.2.1 (hu ▸ hspb_add j hj), fun a n hva k hk j hj e => ?_⟩
    rw [hu] at e
    exact hv a n hva k hk (e ▸ hspb_add j hj)
  -- the live allocations of the callee's entry: the caller's, and its slots in its slot region
  have hcsv : ∀ a n, cs.mem.valid a n = true → a + n ≤ 2 ^ 64 ∧ ∀ k < n,
      ¬ Fh (BitVec.ofNat 64 (a + k)) ∧ ¬ OutAt ib spb (BitVec.ofNat 64 (a + k)) := by
    intro a n hv
    simp only [Clif.Mem.valid, List.any_eq_true] at hv
    obtain ⟨x, hx, hcx⟩ := hv
    rcases hal' x hx with hx' | ⟨p, hp, rfl⟩
    · have hv' : cm.valid a n = true := List.any_eq_true.mpr ⟨x, hx', hcx⟩
      obtain ⟨h1, h2⟩ := hmr.valid a n hv'
      exact ⟨h1, fun k hk => ⟨fun hf => h2 k hk hf.1, fun ho => h2 k hk (hout_F _ ho).1⟩⟩
    · obtain ⟨off, hoff, hle⟩ := hfits p hp
      simp only [Clif.Alloc.contains, Bool.and_eq_true, decide_eq_true_eq, hoff,
        Option.getD_some] at hcx
      refine ⟨by omega, fun k hk => ?_⟩
      have e : (BitVec.ofNat 64 (a + k)).toNat = a + k := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun hf => hf.2.2 ⟨by rw [e]; omega, by rw [e]; omega⟩,
        fun ⟨o1, o2⟩ => by rw [e] at o1 o2; omega⟩
  -- the callee's entry memory is related to a body-entry world agreeing with the caller's
  have hRel : ∀ u, spv u = spb → Arm.r .ERR u = .None →
      (∀ a b, cm.valid a 1 = true → cm.bytes a = some b → Arm.read_mem (BitVec.ofNat 64 a) u = b) →
      RelW ⟨Fh, L.syms, (L.A h).af.slotBase, ib⟩ h (spv w₀) cs.frame.slots cs.mem u := by
    intro u hu herru hbu
    refine ⟨⟨⟨fun a b hv hb => ?_, fun a n hv => ⟨(hcsv a n hv).1,
      fun k hk => ((hcsv a n hv).2 k hk).1⟩, hsym'.trans hmr.symbols⟩, fun id b hl => ?_,
      hOut u hu (fun a n hv k hk => ((hcsv a n hv).2 k hk).2)⟩, by rw [hu, hspw₀], herru⟩
    · obtain ⟨hb', hnot⟩ := hby' a b hb
      refine hbu a b ?_ hb'
      simp only [Clif.Mem.valid, List.any_eq_true] at hv ⊢
      obtain ⟨x, hx, hcx⟩ := hv
      rcases hal' x hx with hx' | ⟨p, hp, rfl⟩
      · exact ⟨x, hx', hcx⟩
      · simp only [Clif.Alloc.contains, Bool.and_eq_true, decide_eq_true_eq] at hcx
        exact absurd ⟨hcx.1, by omega⟩ (hnot p hp)
    · rw [hsl'] at hl
      obtain ⟨p, hp, rfl, rfl⟩ := lookup_map_some hl
      obtain ⟨off, hoff, -⟩ := hfits p hp
      refine ⟨off, hoff, ?_⟩
      simp only [Rel.slotReg, hoff, Option.getD_some, hu]
      omega
  have hWE : L.WorldEntry κ (M - 1) h Fh vals cs w₀ := by
    refine ⟨hce, ?_, ?_, ?_, ?_, ?_, fun a ha => ⟨himgF a ha, fun ho => (hout_F a ho).2 ha,
      fun hs => (hslot_F a hs).2 ha⟩, fun hN => by rw [hspw₀]; exact hpl' (hpl hN)⟩
    · refine hRel w₀ hspw₀ ?_ fun a b hv hb => ?_
      · simp only [w₀]
        rw [r_bodyOf _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
          hcOk.world.1 _ (by simp [Masked])]
        exact herr
      · rw [← hmr.bytes a b hv hb]
        have hnF : ¬ F (BitVec.ofNat 64 a) := fun hf =>
          (hmr.valid a 1 hv).2 0 (by omega) (by simpa using hf)
        simp only [Arm.read_mem, Arm.read_store, w₀, mem_bodyOf]
        rw [probeMem_of_not (hnpw cn hsp0 _ hnF), mem_enterAt, L.mem_canon, mem_withImg, if_neg]
        intro hi
        exact hnF (himgF _ hi)
    · intro loc v hmem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      cases loc with
      | stack off =>
        simp only
        have hx29 : Arm.r (.GPR 29#5) w₀ = spv w - 16#64 := by
          have := x29_bodyOf (L.A h).af (enterAt (L.A h) cn)
          rw [if_pos hfr, spv_enterAt, hsp0] at this
          exact this
        rw [hx29, fp_off_eq]
        refine ⟨fun k hk hf => hsav off v hmem k hk hf.1, ?_⟩
        rw [show Arm.read_mem_bytes v.ty.bytes (spv w + BitVec.ofNat 64 off) w₀ =
            Arm.read_mem_bytes v.ty.bytes (spv w + BitVec.ofNat 64 off) w from
          read_mem_bytes_congr _ _ (fun k hk => by
            simp only [w₀, mem_bodyOf]
            rw [probeMem_of_not (hnpw cn hsp0 _ (hsav off v hmem k hk)), mem_enterAt, L.mem_canon,
              mem_withImg, if_neg (fun hi => hsav off v hmem k hk (himgF _ hi))])]
        exact hargs.2.2 off v hmem
      | reg r =>
        obtain ⟨i, hr, hv⟩ := reg_zip _ _ hi
        have hlen := hargs.2.1.1
        obtain ⟨u, hu⟩ : ∃ u, uses[i]? = some u := by
          have hi' : i < uses.length := by
            rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
          exact ⟨uses[i]'hi', List.getElem?_eq_getElem _⟩
        have hvh := hargs.2.1.2 i v u hv hu
        have hrA : r.isArgReg = true := harg r (List.mem_of_getElem? hr)
        simp only
        rw [show regVal w₀ r = regVal (placeArgs (regLocs h.sig) uses (L.withImg w)) r by
          simp only [w₀]; rw [regVal_bodyOf _ _ hrA, regVal_enterAt _ _ hrA, L.regVal_canon _ _ _ hrA],
          placeArgs_regVal _ _ _ hnd harg hr hu]
        refine vHolds_setVal ?_ hvh
        have hty := hce.sig
        have hvmem : v ∈ vals := List.of_mem_zip hmem |>.2
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hvmem
        have e := congrArg (·[j]?) hty
        simp only [List.getElem?_map, hj, Option.map_some] at e
        cases hp : h.sig.params[j]? with
        | none => rw [hp] at e; cases e
        | some p =>
          rw [hp] at e
          simp only [Option.map_some, Option.some.injEq] at e
          rw [e]; exact hwid p (List.mem_of_getElem? hp)
    · rw [hspw₀, hB]; omega
    · intro a ha
      rw [hspw₀] at ha
      obtain ⟨h1, h2⟩ := ha
      rw [hB] at h1 h2
      have hd := hdead a ⟨by omega, by omega⟩
      exact ⟨⟨hd.1, fun ⟨o1, o2⟩ => by rw [hspb] at o1; omega,
        fun ⟨o1, o2⟩ => by rw [hspb] at o1; omega⟩, hd.2⟩
    · rw [hspw₀, hB, hdrop]; omega
  obtain ⟨us, outs, wf, hus, hlen, hhold, hmemR, hrs, hall, hni⟩ :=
    ih h hh Fh vals cs w₀ m rvals cm' hWE hm
  -- the callee's live allocations after the call are outside the caller's `F`
  have hmemF : MemRel F L.syms cm' wf := by
    refine ⟨hmemR.bytes, fun a n hv => ?_, hmemR.symbols⟩
    by_cases hN : L.NeedSlots
    · exact hmr.valid a n (Clif.runLoop_allocs hL.free (hL.baseKeepsAllocs hN) Nr cs rvals cm'
        (runInv_entry hh hce) (Clif.initState_allocInv hinit) hrunN a n hv)
    have hsl1 := hsl0 hN
    have hsz1 : sz = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves := by
      obtain ⟨g, hg, hcg⟩ := hcal
      exact hL.calleeFrame g hg h hcg hsl1
    by_cases hib0 : ib = 0
    · obtain ⟨h1, h2⟩ := hmemR.valid a n hv
      exact ⟨h1, fun k hk hf => h2 k hk ⟨hf, fun ⟨o1, o2⟩ => by omega,
        fun ⟨o1, o2⟩ => by omega⟩⟩
    · obtain ⟨-, pl, hcm⟩ := initState_noSlots hpf hsl1 hinit
      have hv0 := runLoop_valid hL.free (hL.baseNoAlloc ⟨h, hh, hib0⟩) (L.slotFree hN) Nr
        cs rvals cm' (runInv_entry hh hce)
        (fun hkk => by
          have ⟨k0, hk0, hnk⟩ := hkk
          refine ⟨(hL.indScope k0 hk0 hnk).keep, fun h' hh' hs' =>
            hL.addrSlots hN ⟨h, hh, hib0⟩ hkk h' hh' ?_⟩
          rw [hcm] at hs'; rwa [← hmr.symbols]) hrunN a n hv
      rw [hcm] at hv0
      exact hmr.valid a n hv0
  -- the callee's activation from a caller state `t`
  let G : BitVec 64 → Prop :=
    fun a => F a ∧ ¬ StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a
  have hcode : ∀ t, ∀ a, CodeAddr (enterAt (L.A h) t) a → L.Img a := fun t a ha =>
    hL.imgAddr h hh a (by simpa [CodeAddr] using ha)
  have hME : ∀ t w₀', spv t = spv w → Arm.r .ERR t = .None →
      (∀ a, L.Img a → t.mem a = L.imgMem a) →
      BodyEntryW Fh (L.A h).vcp.EntryArg (L.A h).af (enterAt (L.A h) t) w₀' →
      L.MachEntry κ (M - 1) h Fh G (Arm.r .PC t + 4) (enterAt (L.A h) t) w₀' := by
    intro t w₀' hst herrt himgt hbw
    have hspt : spv (enterAt (L.A h) t) = spv w := by rw [spv_enterAt]; exact hst
    have hFrame : frameWG (κ (M - 1) h) ib (RAFrame.compute (L.A h).vcp (L.A h).rf).size
        (L.A h).af G (enterAt (L.A h) t) = Fh := by
      funext a
      apply propext
      rw [frameWG_out hfr (by rw [hspt, ← hdrop]; exact hroom) hib_le (size_le_frameBody hc.alloc), ← hdrop, hspt]
      constructor
      · rintro (⟨hb, hno, hns⟩ | hc | hg)
        · exact ⟨(hdead a hb).1, hno, hns⟩
        · exact ⟨himgF a (hcode t a hc), fun ho => (hout_F a ho).2 (hcode t a hc),
            fun hs => (hslot_F a hs).2 (hcode t a hc)⟩
        · exact ⟨hg.1, fun ho => hg.2 (hout_reg a ho), fun hs => hg.2 (hslot_reg a hs)⟩
      · intro ⟨hF, hno, hns⟩
        by_cases hb : StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a
        · exact .inl ⟨hb, hno, hns⟩
        · exact .inr (.inr ⟨hF, hb⟩)
    refine ⟨⟨by simp, fun k wd hk => hL.imgCode h hh _ (fun a ha => by
        rw [mem_enterAt]; exact himgt a ha) k wd hk, by simp, ?_, x30_enterAt _ _, ?_,
        hL.fits h hh⟩, ?_, fun a ha => ?_, hFrame,
      fun a ha => ⟨himgF a ha, fun hb => (hdead a hb).2 ha⟩,
      fun a ha => by rw [mem_enterAt]; exact himgt a ha, hbw⟩
    · rw [r_enterAt _ _ (by simp) (by simp)]; exact herrt
    · rw [hspt]; exact hal
    · refine ⟨stackRoom_of (by rw [hspt, ← hdrop]; exact hroom) fun a ha hb => ?_, hpb⟩
      rw [hspt, ← hdrop] at hb
      exact (hdead a hb).2 (hcode t a ha)
    · rw [hspt]; exact ha.2
  have hpcall : ∀ t k, RaOk (L.A h) (Arm.r .PC t) →
      PostTrace (L.A h).fa (L.A h).af (L.A h).base (L.mach (M - 1) h) (enterAt (L.A h) t) k →
      ArmRet (Arm.r .PC t + 4) (enterAt (L.A h) t)
        (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) →
      (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)).program = (enterAt (L.A h) t).program →
      L.pcall M h t =
        Arm.set_program (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) t.program := by
    intro t k hra htrk hret hprog
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets hc.layout
    show linkedCall _ _ _ = _
    exact linkedCall_eq hc.layout hlm hra (by rw [hdrop]; omega) (by omega) htrk
      ⟨hret.pc, hret.err, hprog.trans (program_enterAt _ _), hret.sp.trans (spv_enterAt _ _)⟩
  have hx29 : Arm.r (.GPR 29#5) w₀ = spv w - 16#64 := by
    have := x29_bodyOf (L.A h).af (enterAt (L.A h) cn)
    rw [if_pos hfr, spv_enterAt, hsp0] at this
    exact this
  -- non-interference: a caller state `t` agreeing with `w` outside `Z ⊇ F`, entered with its
  -- own body-entry world
  have key2 : L.NeedNI → ∀ (Z : BitVec 64 → Prop) (t : Arm.ArmState), (∀ a, F a → Z a) →
      SameWorld Z t w → (∀ a, L.Img a → t.mem a = L.imgMem a) →
      (∀ r ∈ regLocs h.sig, regVal t r = regVal (L.canon h uses w) r) →
      RaOk (L.A h) (Arm.r .PC t) →
      MemRel F L.syms cm t →
      (∀ off v, (ArgLoc.stack off, v) ∈ (locsOf h.sig).zip vals → ∀ k < v.ty.bytes,
        t.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
          w.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) → ∃ k,
      L.pcall M h t =
        Arm.set_program (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) t.program ∧
      ActRet (Arm.r .PC t + 4) Z G us outs wf (enterAt (L.A h) t)
        (runX (L.mach (M - 1) h) k (enterAt (L.A h) t)) := by
    intro hN Z t hFZ hZ himgt hregt hrat hmt hstkt
    have hst : spv t = spv w := hZ.1 _ (by simp [Masked])
    have herrt : Arm.r .ERR t = .None := by rw [hZ.1 _ (by simp [Masked])]; exact herr
    let w₀' := bodyOf (L.A h).af (enterAt (L.A h) t)
    let D : BitVec 64 → Prop := fun a => Z a ∧ ¬ Fh a
    have hspw₀' : spv w₀' = spb := by
      simp only [w₀']; rw [spv_bodyOf, spv_enterAt, hst]
    have hbw : BodyEntryW Fh (L.A h).vcp.EntryArg (L.A h).af (enterAt (L.A h) t) w₀' :=
      ⟨spv_bodyOf _ _, x29_bodyOf _ _, fun r hr => regVal_bodyOf _ _
        (harg r (hL.entryRegs h hh r hr)), fun f hf h29 h31 => r_bodyOf_probeR _ _ h29 h31,
        fun a _ => by simp [w₀'], by simp [w₀']⟩
    have hrel' : RelW ⟨Fh, L.syms, (L.A h).af.slotBase, ib⟩ h (spv w₀) cs.frame.slots cs.mem w₀' := by
      refine hRel w₀' hspw₀' ?_ fun a b hv hb => ?_
      · simp only [w₀']
        rw [r_bodyOf _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp)]
        exact herrt
      · have := hmt.bytes a b hv hb
        have hnF : ¬ F (BitVec.ofNat 64 a) := fun hf =>
          (hmt.valid a 1 hv).2 0 (by omega) (by simpa using hf)
        simp only [Arm.read_mem, Arm.read_store, w₀', mem_bodyOf] at this ⊢
        rw [probeMem_of_not (hnpw t hst _ hnF), mem_enterAt]
        exact this
    have hsw : SameWorld (fun a => Fh a ∨ D a) w₀ w₀' := by
      refine ⟨fun f hf => ?_, fun a ha => ?_, by simp [w₀, w₀']⟩
      · by_cases h29 : f = .GPR 29#5
        · subst h29
          have e1 := x29_bodyOf (L.A h).af (enterAt (L.A h) cn)
          have e2 := x29_bodyOf (L.A h).af (enterAt (L.A h) t)
          simp only [xreg] at e1 e2
          rw [e1, e2, spv_enterAt, spv_enterAt, hsp0, hst, if_pos hfr, if_pos hfr]
        by_cases h31 : f = .GPR 31#5
        · subst h31
          show spv w₀ = spv w₀'
          rw [hspw₀, hspw₀']
        have hpc : f ≠ .PC := by rintro rfl; exact hf trivial
        have h30 : f ≠ .GPR 30#5 := by rintro rfl; exact hf (by simp [Masked])
        rw [r_bodyOf_probeR _ _ h29 h31, r_bodyOf_probeR _ _ h29 h31]; refine probeR_congr ?_; rw [r_enterAt _ _ hpc h30, r_enterAt _ _ hpc h30,
          hcOk.world.1 f hf, hZ.1 f hf]
      · have hnZ : ¬ Z a := fun hz => by
          by_cases hf : Fh a
          · exact ha (.inl hf)
          · exact ha (.inr ⟨hz, hf⟩)
        simp only [w₀, w₀', mem_bodyOf]
        exact probeMem_congr (by rw [spv_enterAt, spv_enterAt, hsp0, hst])
          (by rw [mem_enterAt, mem_enterAt, hcOk.world.2.1 a (fun hf => hnZ (hFZ a hf)), hZ.2.1 a hnZ])
    have hreg : ∀ r v, (ArgLoc.reg r, v) ∈ (locsOf h.sig).zip vals →
        regVal w₀' r = regVal w₀ r := by
      intro r v hm
      have hrl : r ∈ regLocs h.sig :=
        List.mem_filterMap.mpr ⟨.reg r, (List.of_mem_zip hm).1, rfl⟩
      have hrA := harg r hrl
      simp only [w₀, w₀']
      rw [regVal_bodyOf _ _ hrA, regVal_bodyOf _ _ hrA, regVal_enterAt _ _ hrA,
        regVal_enterAt _ _ hrA, hregt r hrl]
    have hstk : ∀ off v, (ArgLoc.stack off, v) ∈ (locsOf h.sig).zip vals → ∀ k < v.ty.bytes,
        w₀'.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k) =
          w₀.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k) := by
      intro off v hm k hk
      rw [hx29, fp_off_eq]
      have hnF := hsav off v hm k hk
      simp only [w₀, w₀', mem_bodyOf]
      exact probeMem_congr (by rw [spv_enterAt, spv_enterAt, hsp0, hst])
        (by rw [mem_enterAt, mem_enterAt, hstkt off v hm k hk, hcOk.world.2.1 _ hnF])
    obtain ⟨k, hret, htrk⟩ := hni hN D w₀' hrel' hsw hreg hstk G (Arm.r .PC t + 4)
      (enterAt (L.A h) t) (hME t w₀' hst herrt himgt hbw)
    refine ⟨k, hpcall t k hrat htrk hret.ret hret.prog, ⟨hret.ret, hret.regs, fun a ha => hret.mem a
      (fun h' => ha (h'.elim (fun h1 => hFZ a h1.1) (fun h2 => h2.1))), hret.fields, hret.gkeep,
      hret.prog⟩⟩
  refine ⟨us, outs, wf, hus, hlen, hhold, hmemF, hrs, fun t ht => ?_, key2⟩
  by_cases hN : L.NeedNI
  · refine key2 hN F t (fun _ h => h) ht.world ht.img ht.regs ht.ra ⟨fun a b hv hb => ?_,
      hmr.valid, hmr.symbols⟩ fun off v hm k hk => ht.world.2.1 _ (hsav off v hm k hk)
    rw [← hmr.bytes a b hv hb]
    simp only [Arm.read_mem, Arm.read_store]
    exact ht.world.2.1 _ (by simpa using (hmr.valid a 1 hv).2 0 (by omega))
  · -- no outgoing area: the canonical body-entry world is the actual activation's
    obtain ⟨hib0, hsz0⟩ := hib.resolve_right hN
    have hFh : Fh = F := funext fun a => propext ⟨fun h => h.1, fun h => ⟨h, fun ⟨o1, o2⟩ => by
      omega, fun ⟨o1, o2⟩ => by omega⟩⟩
    have hbw : BodyEntryW Fh (L.A h).vcp.EntryArg (L.A h).af (enterAt (L.A h) t) w₀ := by
      rw [hFh]; exact L.bodyEntryW_compat hL hh himgF ht
    have hst : spv t = spv w := ht.world.1 _ (by simp [Masked])
    have herrt : Arm.r .ERR t = .None := by rw [ht.world.1 _ (by simp [Masked])]; exact herr
    obtain ⟨k, hret, htrk⟩ := hall G (Arm.r .PC t + 4) (enterAt (L.A h) t)
      (hME t w₀ hst herrt ht.img hbw)
    exact ⟨k, hpcall t k ht.ra htrk hret.ret hret.prog, ⟨hret.ret, hret.regs, fun a ha => hret.mem a
      (fun h' => ha h'.1), hret.fields, hret.gkeep, hret.prog⟩⟩

end LinkSys

theorem func?_of_mem {P : Clif.Program} (hnd : (P.funcs.map (·.name)).Nodup) {h : Clif.Function}
    (hh : h ∈ P.funcs) : P.func? h.name = some h := by
  cases e : P.func? h.name with
  | none => exact absurd rfl (Clif.Program.func?_none e h hh)
  | some g =>
    obtain ⟨hg, hgn⟩ := Clif.Program.func?_some e
    rw [Clif.name_inj hnd hg hh hgn]

/-! ## The hooks and the external semantics of the linked system -/

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem hooks_base {M : Nat} {d : Option String} (h : L.BaseDest d) (u : Arm.ArmState)
    (hn : d = none → (blrTarget u).bind (symCallee L.Xb L.P) = none) :
    (L.hooks M).call d u = L.Hb.call d u := by
  rw [hooks_call]
  rcases h with rfl | ⟨n, rfl, hpf⟩
  · simp only [callHook, hn rfl]
  · simp only [callHook, hpf]

theorem hooks_tls (M : Nat) : (L.hooks M).tls = L.Hb.tls := by cases M <;> rfl

theorem hooks_some {M : Nat} {n : String} {h : Clif.Function} (hpf : L.P.func? n = some h)
    (u : Arm.ArmState) : (L.hooks M).call (some n) u = L.pcall M h u := by
  rw [hooks_call]; simp only [callHook, hpf]

theorem hooks_none {M : Nat} {h : Clif.Function} {u : Arm.ArmState}
    (hb : (blrTarget u).bind (symCallee L.Xb L.P) = some h) :
    (L.hooks M).call none u = L.pcall M h u := by
  rw [hooks_call]; simp only [callHook, hb]

theorem pcall_pc (M : Nat) (h : Clif.Function) (u : Arm.ArmState) :
    (L.pcall M h u).program = u.program ∧ Arm.r .PC (L.pcall M h u) = Arm.r .PC u + 4 := by
  have hj : (junkAt u).program = u.program ∧ Arm.r .PC (junkAt u) = Arm.r .PC u + 4 := by
    simp only [junkAt, Arm.w_program, true_and]
    rw [Arm.r_of_w_different (by simp), Arm.r_of_w_same]
  cases M with
  | zero => exact hj
  | succ M =>
    simp only [pcall, linkedCall]
    split
    · rename_i hex
      have := (firstNat_spec _ hex).1
      exact ⟨rfl, by rw [r_set_program]; exact this.1⟩
    · exact hj

theorem X_base {M : Nat} {g : Clif.Function} {n : String} (hn : L.P.func? n = none)
    (uses : List CV) (w : Arm.ArmState) (F : BitVec 64 → Prop) :
    (L.X κ M g F).call (some n) uses w = L.Xb.call (some n) uses w := by
  simp [X, hn]

theorem X_prog {M : Nat} {g : Clif.Function} {n : String} {h : Clif.Function}
    (hpf : L.P.func? n = some h) (uses : List CV) (w : Arm.ArmState) (F : BitVec 64 → Prop) :
    (L.X κ M g F).call (some n) uses w = L.progX κ M F h uses w := by
  simp [X, hpf]

theorem X_none {M : Nat} {g : Clif.Function} {F : BitVec 64 → Prop} {u : CV} {args : List CV}
    {w : Arm.ArmState} (hn : symCallee L.Xb L.P (lo64 u) = none) :
    (L.X κ M g F).call none (u :: args) w = L.Xb.call none (u :: args) w := by
  simp [X, hn]

open Classical in
theorem X_ind {M : Nat} {g : Clif.Function} {F : BitVec 64 → Prop} {u : CV} {args : List CV}
    {w : Arm.ArmState}
    {h : Clif.Function} (hs : symCallee L.Xb L.P (lo64 u) = some h) :
    (L.X κ M g F).call none (u :: args) w = if L.IndTo g h ∧ args.length = (regLocs h.sig).length
      then L.progX κ M F h args w else none := by
  simp only [X, hs]

theorem progX_ext {M : Nat} {F : BitVec 64 → Prop} {h : Clif.Function}
    {uses : List CV} {w : Arm.ArmState} {outs : List CV} {w' : Arm.ArmState}
    (hx : L.progX κ M F h uses w = some (outs, w')) :
    Arm.r .ERR w' = .None ∧ w'.program = w.program := by
  unfold progX at hx
  split at hx
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    exact ⟨hc.2, by rw [(L.pcall_pc M h _).1, L.program_canon]⟩
  · cases hx

theorem X_ext (hL : L.Ok) {M : Nat} {g : Clif.Function} {F : BitVec 64 → Prop} {d : Option String}
    {uses : List CV} {w : Arm.ArmState} {outs : List CV} {w' : Arm.ArmState}
    (hx : (L.X κ M g F).call d uses w = some (outs, w'))
    (herr : Arm.r .ERR w = .None) : Arm.r .ERR w' = .None ∧ w'.program = w.program := by
  cases d with
  | some n =>
    cases hpf : L.P.func? n with
    | none =>
      rw [L.X_base hpf _ _ F] at hx
      exact hL.baseExt _ _ _ _ _ (.inr ⟨n, rfl, hpf⟩) hx herr
    | some h =>
      rw [L.X_prog hpf _ _ F] at hx
      exact L.progX_ext hx
  | none =>
    cases uses with
    | nil => exact hL.baseExt _ _ _ _ _ (.inl rfl) hx herr
    | cons u args =>
      cases hs : symCallee L.Xb L.P (lo64 u) with
      | none =>
        rw [L.X_none hs] at hx
        exact hL.baseExt _ _ _ _ _ (.inl rfl) hx herr
      | some h =>
        rw [L.X_ind hs] at hx
        split at hx
        · exact L.progX_ext hx
        · cases hx

end LinkSys

/-! ## The callee contract of the linked machine -/

theorem setVal_regVal (t : Arm.ArmState) (r : Reg) : setVal r (regVal t r) = regVal t r := by
  cases r with
  | x n =>
    simp only [setVal, regVal, ofX, lo64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := (Arm.r (.GPR (rnum n)) t).isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | _ => rfl

theorem stackBelow_mono {m n : Nat} {sp a : BitVec 64} (h : StackBelow m sp a) (hmn : m ≤ n) :
    StackBelow n sp a := ⟨h.1, by have := h.2; omega⟩

theorem regVal_set_program (s : Arm.ArmState) (p : Arm.Program) (r : Reg) :
    regVal (Arm.set_program s p) r = regVal s r := by
  cases r <;> simp only [regVal] <;> first | rfl | rw [r_set_program]

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem K_succ (M : Nat) (hM : 0 < M) : L.K M = L.K (M - 1) + L.D := by
  simp only [K]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_succ]
  omega

theorem callee_mem {g h : Clif.Function} (hc : L.Callee g h) : h ∈ L.P.funcs := by
  rcases hc with ⟨_, -, n, -, hpf⟩ | ⟨e, -, hpf⟩ | ⟨hh, -⟩
  · exact (Clif.Program.func?_some hpf).1
  · exact (Clif.Program.func?_some hpf).1
  · exact hh

/-- `K` is a budget (every frame at most `D`, `Ok.depth`; every function's probes at most
`pbMax`). -/
theorem budget_K (hL : L.Ok) : L.Budget fun M _ => L.K M := by
  refine ⟨fun M g _ h hc => ?_, fun M g hg => ?_⟩
  · have := hL.depth h (L.callee_mem hc)
    simp only [K, Nat.mul_succ]
    omega
  · have := L.probeBelow_le_pbMax hg
    simp only [K]
    omega

theorem mem_zip_of_mem_zip_take {α β : Type} {l : List α} {o : List β} {n : Nat} {p : α × β}
    (h : p ∈ l.zip (o.take n)) : p ∈ l.zip o := by
  induction l generalizing o n with
  | nil => simp at h
  | cons a l ih =>
    cases o with
    | nil => simp at h
    | cons b o =>
      cases n with
      | zero => simp at h
      | succ n =>
        simp only [List.take_succ_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
        exact h.imp_right ih

/-- **The core of the operand-view obligation of a call of the function `h` of `P`** (by `bl`
or `blr`) in the linked machine at depth `M` (from the linking statement at depth `M - 1`): from
a caller state `t` whose arguments are in `h`'s parameter registers (`hLu`), the linked call
gives `progX`'s results (in x0.., `hLd`) and world. -/
theorem progOsCore (hL : L.Ok) [hR : L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g h : Clif.Function}
    (hg : g ∈ L.P.funcs) (hh : h ∈ L.P.funcs)
    (hcallee : L.Callee g h)
    {F G : BitVec 64 → Prop} {s0 : Arm.ArmState} (himgF : ∀ a, L.Img a → F a)
    (himgG : ∀ a, L.Img a → G a) (himgS : ∀ a, L.Img a → s0.mem a = L.imgMem a)
    {Lu : List (Nat × Reg)} {Ld : List (Reg × Nat)} (hLu : Lu.map (·.2) = regLocs h.sig)
    (hLd : (Ld.map (·.1)).take (sigRets h.sig).length =
      (List.range (min (sigRets h.sig).length Ld.length)).map Reg.x)
    {info : CallInfo} (hdefs0 : info.defs = callDefs Ld)
    {ops : Array Operand} {regs : Array Reg}
    (hdefs : ((ops.zip regs).toList.filter (·.1.isDef)) = (callDefOps Ld).zip (Ld.map (·.1)))
    {t w w' : Arm.ArmState} {o outs : List CV}
    (hK : κ M g ≤ (spOf t).toNat) (hG : ∀ a, G a → t.mem a = s0.mem a)
    (hra : RaOk (L.A h) (Arm.r .PC t))
    (hsw : SameWorld F t w)
    (hx : L.progX κ M F h (Lu.map (fun q => regVal t q.2)) w = some (o, w'))
    (houts : ∃ n, outs = o.take n) :
    SameWorld F (L.pcall M h t) w' ∧
      FrameKeep (fun a => F a ∧ ¬ StackBelow (κ M g) (spOf t) a) t (L.pcall M h t) ∧
      (∀ p ∈ defRegs ops regs outs, regVal (L.pcall M h t) p.1.2 = p.2) ∧
      (∀ r, r.allocatable = true → (∀ p ∈ (ops.zip regs).toList, p.1.isDef = true → p.2 ≠ r) →
        r ∉ (MInst.call info).clobbers → regVal (L.pcall M h t) r = regVal t r) ∧
      (∀ r ∈ (MInst.call info).clobbers, r ∈ calleeSaved →
        ckeep r (regVal (L.pcall M h t) r) = ckeep r (regVal t r)) := by
  have hpf := func?_of_mem hL.names hh
  have hib : ((RAFrame.compute (L.A h).vcp (L.A h).rf).intBase = 0 ∧
      (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves) ∨ L.NeedNI := by
    by_cases h0 : (RAFrame.compute (L.A h).vcp (L.A h).rf).intBase = 0
    · by_cases h1 : (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves
      · exact .inl ⟨h0, h1⟩
      · exact .inr ⟨g, hg, h, hcallee, .inr h1⟩
    · exact .inr ⟨g, hg, h, hcallee, .inl h0⟩
  obtain ⟨hnd, harg, -⟩ := hL.argRegs h hh
  generalize huses : Lu.map (fun q => regVal t q.2) = uses at hx
  unfold progX at hx
  have hcond : L.Cond κ M F h uses w ∧
      Arm.r .ERR (L.pcall M h (L.canon h uses w)) = .None :=
    Classical.byContradiction fun hc => by rw [if_neg hc] at hx; cases hx
  rw [if_pos hcond] at hx
  obtain ⟨⟨hM, herrw, halw, hroom, hdead, vals, cm, cs, rvals, cm', hmr, hargs, hsav, hpl, hinit,
    hrun⟩,
    -⟩ := hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨us, outsV, wf, hus, hlen, hhold, hmemR, hrs, hcall, -⟩ :=
    L.progCall hL hM (ih hM) hpf ⟨g, hg, hcallee⟩ hib himgF herrw halw hroom hdead (hκ.2 _ h hh) hmr
      hargs hsav hpl hinit hrun
  -- the caller state is compatible with the canonical one
  have hcOk : L.CallerOk F h uses w t := by
    refine ⟨hsw, fun a ha => (hG a (himgG a ha)).trans (himgS a ha), fun r hr => ?_,
      hra⟩
    rw [← hLu] at hr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hrA : r.isArgReg = true := harg r (by rw [← hLu]; exact List.mem_of_getElem? hj)
    have hu : uses[j]? = some (regVal t r) := by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨q, hq, rfl⟩ := hj
      simp [← huses, hq]
    rw [L.regVal_canon _ _ _ hrA, placeArgs_regVal _ _ _ hnd harg (by rw [← hLu]; exact hj) hu,
      setVal_regVal]
  obtain ⟨ks, hs_eq, hs_ret⟩ := hcall t hcOk
  obtain ⟨kc, hc_eq, hc_ret⟩ := hcall _ (L.callerOk_canon hL hh himgF uses w)
  -- the allocated call
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the world
    rw [hs_eq, hc_eq]
    refine ⟨fun f hf => ?_, fun a ha => ?_, ?_⟩
    · rw [r_set_program, r_set_program]
      by_cases h29 : f = .GPR 29#5
      · subst h29
        have e1 := hs_ret.ret.savedX 29 (by decide)
        have e2 := hc_ret.ret.savedX 29 (by decide)
        simp only [xreg] at e1 e2
        rw [show (BitVec.ofNat 5 29) = 29#5 from rfl] at e1 e2
        rw [e1, e2, r_enterAt _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
          (L.callerOk_canon hL hh himgF uses w).world.1 _ hf, hsw.1 _ hf]
      by_cases h31 : f = .GPR 31#5
      · subst h31
        have e1 := hs_ret.ret.sp
        have e2 := hc_ret.ret.sp
        simp only [spv] at e1 e2
        rw [e1, e2, r_enterAt _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
          (L.callerOk_canon hL hh himgF uses w).world.1 _ hf, hsw.1 _ hf]
      · rw [hs_ret.fields f hf h29 h31, hc_ret.fields f hf h29 h31]
    · simp only [mem_set_program]
      rw [hs_ret.mem a ha, hc_ret.mem a ha]
    · simp only [program_set_program]
      rw [hsw.2.2, L.program_canon]
  · -- the frame outside the dead stack
    rw [hs_eq]
    refine ⟨?_, fun a ⟨ha, hb⟩ => ?_, ?_⟩
    · show spv (Arm.set_program _ _) = spv t
      simp only [spv]; rw [r_set_program]
      have := hs_ret.ret.sp
      simp only [spv] at this
      rw [this, r_enterAt _ _ (by simp) (by simp)]
    · rw [mem_set_program, hs_ret.gkeep a ⟨ha, fun hb' => hb ?_⟩, mem_enterAt]
      have hsp : spv w = spOf t := (hsw.1 (.GPR 31#5) (by simp [Masked])).symm
      rw [hsp] at hb'
      exact stackBelow_mono hb' (L.budget_step hκ hM hg hcallee)
    · rw [r_set_program]
      exact (hs_ret.ret.savedX 29 (by simp [calleeSavedX]; exact ⟨10, by omega, rfl⟩)).trans
        (r_enterAt _ _ (by simp) (by simp))
  · -- the results
    intro p hp
    obtain ⟨⟨op, r⟩, x⟩ := p
    rw [defRegs] at hp
    obtain ⟨n, rfl⟩ := houts
    replace hp := mem_zip_of_mem_zip_take hp
    rw [hdefs] at hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    simp only [List.getElem?_zip_eq_some] at hj
    obtain ⟨⟨-, hr⟩, hx⟩ := hj
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨j2, hj2, rfl⟩ := hx
    have hjr' : j < h.sig.returns.length := by
      have := (List.getElem?_eq_some_iff.mp hj2).1; simpa using this
    have hjr : j < (sigRets h.sig).length := Nat.lt_of_lt_of_le hjr' (returns_le_sigRets _)
    have hjL : j < Ld.length := by
      have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
    have e : ((Ld.map (·.1)).take (sigRets h.sig).length)[j]? = (Ld.map (·.1))[j]? := by
      rw [List.getElem?_take]; simp [hjr]
    rw [← e, hLd] at hr
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hr
    obtain ⟨j1, hj1, rfl⟩ := hr
    rw [List.getElem?_range (by omega : j < min (sigRets h.sig).length Ld.length),
      Option.some.injEq] at hj1
    rw [List.getElem?_range hjr', Option.some.injEq] at hj2
    subst hj1 hj2
    show regVal _ (Reg.x j) = regVal _ (Reg.x j)
    rw [hs_eq, regVal_set_program, hc_eq, regVal_set_program]
    -- the `j`-th result register is a return register of the callee
    obtain ⟨Nr, hrunN⟩ := hR.runs M cs _ hrun (.inl ⟨_, _, rfl⟩)
    have hrt := Clif.runLoop_returned_tys hL.free Nr cs rvals cm'
      (runInv_entry hh (clifEntry_initState hpf hinit)) hrunN
    have hbot : cs.bottom = h := by
      have hce := clifEntry_initState (f := h) hpf hinit
      simp [Clif.State.bottom, hce.callers, hce.func]
    rw [hbot] at hrt
    have hrl : rvals.length = h.sig.returns.length := by
      have := congrArg List.length hrt
      simpa only [List.length_map, Clif.AbiParam.tys] using this
    have hju : j < us.length := by have := hhold.1; omega
    have hus_j : us[j]? = some ((us[j]'hju).1, Reg.x j) := by
      have := congrArg (·[j]?) hus
      simp only [List.getElem?_map, List.getElem?_range hju, List.getElem?_eq_getElem hju,
        Option.map_some, Option.some.injEq, retX_lt (hrl ▸ hjr')] at this
      rw [List.getElem?_eq_getElem hju, ← this]
    have hoj : outsV[j]? = some (outsV[j]'(by omega)) := List.getElem?_eq_getElem _
    rw [hs_ret.regs j _ _ _ hus_j hoj, hc_ret.regs j _ _ _ hus_j hoj]
  · -- the registers the callee preserves
    intro r hr hnd' hnc
    rw [hs_eq, regVal_set_program]
    have hnotd : r ∉ Ld.map (·.1) := by
      intro hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have hmem : (⟨⟨q.2, .int, .def, .late, .fixed q.1⟩, q.1⟩ : Operand × Reg) ∈
          (ops.zip regs).toList := by
        have h1 : (⟨⟨q.2, .int, .def, .late, .fixed q.1⟩, q.1⟩ : Operand × Reg) ∈
            (callDefOps Ld).zip (Ld.map (·.1)) := List.mem_iff_getElem?.mpr (by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
          exact ⟨i, by simp [callDefOps, List.getElem?_zip_eq_some, hi]⟩)
        rw [← hdefs] at h1
        exact (List.mem_filter.mp h1).1
      exact hnd' _ hmem rfl rfl
    have hnD : r ∉ defaultAapcsClobbers := by
      intro hm
      apply hnc
      simp only [MInst.clobbers, List.mem_filter, hm, true_and, hdefs0, callDefs]
      simp only [List.any_map, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact fun q hq e => hnotd (List.mem_map.mpr ⟨q, hq, by simpa using e⟩)
    rcases allocatable_cases hr with ⟨m, rfl, hm, h16, h17, h18⟩ | ⟨m, rfl, hm⟩
    · have h19 : 19 ≤ m :=
        Classical.byContradiction fun hc => hnD (by simp [defaultAapcsClobbers]; omega)
      have e := hs_ret.ret.savedX m (by simp [calleeSavedX]; exact ⟨m - 19, by omega, by omega⟩)
      simp only [xreg] at e
      simp only [regVal]
      rw [show rnum m = BitVec.ofNat 5 m from rfl, e, r_enterAt _ _ (by simp) (fun e' => by
        have := congrArg (fun f => match f with | Arm.StateField.GPR i => i.toNat | _ => 0) e'
        simp [rnum_toNat (show m < 32 by omega)] at this; omega)]
    · exact absurd (by simp [defaultAapcsClobbers]; omega) hnD
  · -- the callee-saved registers the call clobbers: the low halves of v8–v15
    intro r hr hcs
    rw [hs_eq, regVal_set_program]
    have hrD : r ∈ defaultAapcsClobbers := (List.mem_filter.mp hr).1
    simp only [calleeSaved, List.mem_append, List.mem_map, List.mem_range] at hcs
    rcases hcs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact absurd hrD (by simp [defaultAapcsClobbers]; omega)
    · have e := hs_ret.ret.savedV (8 + i) (by omega) (by omega)
      simp only [ckeep, regVal]
      rw [show rnum (8 + i) = BitVec.ofNat 5 (8 + i) from rfl, e,
        r_enterAt _ _ (by simp) (by simp)]


/-- A `blr` target that is the address of the function `h` of `P` and of the symbol `n` (a call
through `n`'s GOT entry) is `h` named `n`. -/
theorem got_target (hL : L.Ok) {a : BitVec 64} {h : Clif.Function} {n : String}
    (hs : symCallee L.Xb L.P a = some h) (e : a = L.Xb.sym n 0) : n = h.name := by
  have hh : h ∈ L.P.funcs := List.mem_of_find?_eq_some hs
  have := List.find?_some hs
  simp only [beq_iff_eq] at this
  exact hL.symInj h hh n (this.trans e)

/-- **The operand-view obligation of a call (`bl`) of a function of `P`** in the linked machine at
depth `M` (from the linking statement at depth `M - 1`). -/
theorem progOs (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F G : BitVec 64 → Prop} {s0 : Arm.ArmState} (himgF : ∀ a, L.Img a → F a)
    (himgG : ∀ a, L.Img a → G a) (himgS : ∀ a, L.Img a → s0.mem a = L.imgMem a)
    {info : CallInfo} {h : Clif.Function} (hsite : L.ProgSite g info h) (ctx : FnCtx) :
    CallSoundCtlG F (κ M g) G s0 (CallAt (L.A g).fa (L.A g).base) (callExec (L.hooks M))
      (csemV (GotV (L.A g).vcp) F ctx (L.X κ M g F)) (.call info) .next := by
  have ⟨_, n, hdest, hpf⟩ := hsite
  obtain ⟨hh, hname⟩ := Clif.Program.func?_some hpf
  subst hname
  obtain ⟨n', Lu, Ld, hinfo, hLu, hLd⟩ := hL.callRegs g hg info h hsite
  subst hinfo
  cases hdest
  intro t hK hD hG c wh ops regs i' w outs w' hops hst hasg hP hsw hal herr hsem
  replace hsem := csemV_sub hsem
  rw [operands_call_sym] at hops
  cases hops
  obtain ⟨hsz', hloc, -, -⟩ := checkStatic_facts hst
  have hregs := callRegs_eq (regs := regs) (by simpa using hsz')
    (fun p hp r hr => (hloc p hp).2 r hr)
  rw [call_useVals hregs] at hsem
  obtain ⟨o, hx, hout⟩ : ∃ o, L.progX κ M F h (Lu.map (fun q => regVal t q.2)) w = some (o, w') ∧
      outs = o.take (callDefs Ld).length := by
    simp only [csem, Option.map_eq_some_iff, Prod.mk.injEq] at hsem
    obtain ⟨⟨o, w2⟩, hx, rfl, rfl, -⟩ := hsem
    rw [L.X_prog hpf] at hx
    exact ⟨o, hx, rfl⟩
  obtain ⟨us', ds', rfl⟩ := assign_call_sym hasg
  exact ⟨L.pcall M h t, by simp only [callExec, hal, ↓reduceIte, L.hooks_some hpf],
    L.progOsCore hL hκ ih hg hh (.inl ⟨_, hsite⟩) himgF himgG himgS hLu hLd rfl (call_defs hregs) hK hG
      (hL.raCall g hg _ h hsite _ hP.callPc) hsw hx ⟨_, hout⟩⟩

/-- **The operand-view obligation of a `blr` call** in the linked machine at depth `M`: the
target register holds the address of a function of `P` that `g` declares (the linked call of it,
`progOsCore`), of another function of `P` (`X` undefined), or of no function of `P` (the
base's). -/
theorem progOsReg (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F G : BitVec 64 → Prop} {s0 : Arm.ArmState} (himgF : ∀ a, L.Img a → F a)
    (himgG : ∀ a, L.Img a → G a) (himgS : ∀ a, L.Img a → s0.mem a = L.imgMem a)
    {info : CallInfo} (hsite : (L.A g).vcp.CallSite info) (hreg : ∀ n, info.dest ≠ .sym n)
    (ctx : FnCtx) :
    CallSoundCtlG F (κ M g) G s0 (CallAt (L.A g).fa (L.A g).base) (callExec (L.hooks M))
      (csemV (GotV (L.A g).vcp) F ctx (L.X κ M g F)) (.call info) .next := by
  obtain ⟨tv, Lu, Ld, rfl, hregs⟩ := hL.blrRegs g hg info hsite hreg
  intro t hK hD hG c wh ops regs i' w outs w' hops hst hasg hP hsw hal herr hsem
  have hguard := csemV_guard hsem
  replace hsem := csemV_sub hsem
  have hops0 := hops
  rw [operands_call_reg] at hops
  cases hops
  obtain ⟨hsz', hloc, -, -⟩ := checkStatic_facts hst
  obtain ⟨r0, hregs0⟩ := callRegs_eq_reg (regs := regs) (by simpa using hsz')
    (fun p hp r hr => (hloc p hp).2 r hr)
  -- the target register: an allocatable X register
  obtain ⟨n0, rfl, hn0, -⟩ : ∃ n, r0 = .x n ∧ n < 29 ∧ n ≠ 16 := by
    have hmem : (tgtOp tv, Loc.reg r0) ∈
        (((tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray).zip (regs.map Loc.reg)).toList := by
      simp [Array.toList_zip, Array.toList_map, hregs0]
    obtain ⟨n, hn, h29, h16, -⟩ := locOk_int (hloc _ hmem).1
    exact ⟨n, hn, h29, h16⟩
  have hsem0 := hsem
  rw [call_useVals_reg hregs0] at hsem
  -- the allocated call: `blr x n0`
  obtain ⟨r1, us', ds', hr1, rfl⟩ := assign_call_reg hasg
  have h0 : regs[0]? = some (.x n0) := by
    rw [← Array.getElem?_toList, hregs0]; rfl
  rw [h0] at hr1
  cases hr1
  -- the target the machine reads
  have hc := hL.compiled g hg
  obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets hc.layout
  have htgt : blrTarget t = some (lo64 (regVal t (.x n0))) := by
    obtain ⟨j, x, tt, hj, hx, hpc⟩ := hP
    simp only [MInst.callInsn?, Option.some.injEq] at hx
    subst hx
    rw [lo64_regVal_x]
    exact blrTarget_of hc.layout hlm hj hn0 hpc
      (fun k wd hk => hL.imgCode g hg t (fun a ha => (hG a (himgG a ha)).trans (himgS a ha)) k wd hk)
  -- the external semantics' call
  obtain ⟨o, hx, hout⟩ : ∃ o, (L.X κ M g F).call none (regVal t (.x n0) :: Lu.map (fun q => regVal t q.2)) w =
      some (o, w') ∧ outs = o.take (callDefs Ld).length := by
    simp only [csem, Option.map_eq_some_iff, Prod.mk.injEq] at hsem
    obtain ⟨⟨o, w2⟩, hx, rfl, rfl, -⟩ := hsem
    exact ⟨o, hx, rfl⟩
  cases hs : symCallee L.Xb L.P (lo64 (regVal t (.x n0))) with
  | none =>
    -- no function of `P` at the target: the base's contract
    have hb : (blrTarget t).bind (symCallee L.Xb L.P) = none := by rw [htgt]; exact hs
    rw [L.X_none hs] at hx
    have hsem' : csem F ctx L.Xb (.call ⟨.reg (.vreg tv .int), retPairs Lu, callDefs Ld⟩)
        (useVals (tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray regs t) w =
        some (outs, w', .next) := by
      rw [call_useVals_reg hregs0, hout]; simp [csem, hx]
    obtain ⟨s', hex, rest⟩ := hL.baseOs g hg _ hsite (.inl rfl) F (κ M g) G s0
      (CallAt (L.A g).fa (L.A g).base) ctx t hK hD hG c wh _ regs _ w outs w' hops0 hst hasg hP hsw
      hal herr hsem'
    refine ⟨s', ?_, rest⟩
    simp only [callExec] at hex ⊢
    rw [L.hooks_base (.inl rfl) t (fun _ => hb)]
    exact hex
  | some h =>
    rw [L.X_ind hs] at hx
    split at hx
    · rename_i hdecl
      have hh : h ∈ L.P.funcs := List.mem_of_find?_eq_some hs
      have hgot : ∀ n, GotV (L.A g).vcp tv n → n = h.name := by
        intro n hn
        have e := hguard tv n _ rfl hn (operands_call_reg tv Lu Ld) (by simp [tgtOp, Operand.isUse])
        rw [call_useVals_reg hregs0] at e
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at e
        exact L.got_target hL hs e
      obtain ⟨hLu, hLd⟩ := hregs h hh ⟨hdecl.1, hgot⟩ (by rw [← hdecl.2, List.length_map])
      have hb : (blrTarget t).bind (symCallee L.Xb L.P) = some h := by rw [htgt]; exact hs
      exact ⟨L.pcall M h t, by simp only [callExec, hal, ↓reduceIte, L.hooks_none hb],
        L.progOsCore hL hκ ih hg hh (.inr (.inr ⟨hh, hdecl.1.1⟩)) himgF himgG himgS hLu hLd rfl
          (call_defs_reg hregs0) hK hG
          (hL.raBlr g hg _ hsite hreg h hh hdecl.1.1 _ hP.callPc) hsw hx ⟨_, hout⟩⟩
    · cases hx

end LinkSys

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

/-- **The callee contract of the linked machine at depth `M`** for an activation of `g` (from the
linking statement at depth `M - 1`). -/
theorem MachEntry.imgF {M : Nat} {g : Clif.Function} {F G : BitVec 64 → Prop} {ra : BitVec 64}
    {s w₀ : Arm.ArmState} (he : L.MachEntry κ M g F G ra s w₀) : ∀ a, L.Img a → F a :=
  fun a ha => he.hF ▸ .inr (he.imgG a ha)

theorem calleeOk (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F G : BitVec 64 → Prop} {ra : BitVec 64} {s w₀ : Arm.ArmState}
    (he : L.MachEntry κ M g F G ra s w₀) :
    CalleeOkG F (κ M g) G s (CallAt (L.A g).fa (L.A g).base) (L.X κ M g F) (L.hooks M)
      (L.A g).vcp.CallSite (GotV (L.A g).vcp) where
  os ctx info hsite := by
    cases hd : info.dest with
    | reg r =>
      exact L.progOsReg hL hκ ih hg he.imgF he.imgG he.imgS hsite (fun n => by rw [hd]; simp) ctx
    | sym n =>
    have hdest := hd
    cases hpf : L.P.func? n with
    | some h => exact L.progOs hL hκ ih hg he.imgF he.imgG he.imgS ⟨hsite, n, hdest, hpf⟩ ctx
    | none =>
      have hb : L.BaseDest (destOf info) := .inr ⟨n, by simp [destOf, hdest], hpf⟩
      have h0 := hL.baseOs g hg info hsite hb F (κ M g) G s (CallAt (L.A g).fa (L.A g).base) ctx
      intro t h1 h2 h3 c wh ops regs i' w outs w' hops hst hasg h4 hsw hal herr hsem
      obtain ⟨d, us, ds⟩ := info
      simp only at hdest
      subst hdest
      have hsem' : csem F ctx L.Xb (.call ⟨.sym n, us, ds⟩) (useVals ops regs t) w =
          some (outs, w', .next) := by
        rw [← csemV_sub hsem]; simp [csem, L.X_base hpf _ _ F]
      obtain ⟨s', hex, rest⟩ :=
        h0 t h1 h2 h3 c wh ops regs i' w outs w' hops hst hasg h4 hsw hal herr hsem'
      refine ⟨s', ?_, rest⟩
      obtain ⟨us', ds', rfl⟩ := assign_call_sym hasg
      simp only [callExec] at hex ⊢
      rw [L.hooks_base (.inr ⟨n, rfl, hpf⟩) t (fun h => by cases h)]
      exact hex
  pc d u herr hal := by
    cases d with
    | none =>
      cases hb : (blrTarget u).bind (symCallee L.Xb L.P) with
      | none =>
        rw [L.hooks_base (.inl rfl) u (fun _ => hb)]; exact hL.basePc _ _ (.inl rfl) herr hal
      | some h => rw [L.hooks_none hb]; exact (L.pcall_pc M h u).2
    | some n =>
      cases hpf : L.P.func? n with
      | none =>
        rw [L.hooks_base (.inr ⟨n, rfl, hpf⟩) u (fun h => by cases h)]
        exact hL.basePc _ _ (.inr ⟨n, rfl, hpf⟩) herr hal
      | some h => rw [L.hooks_some hpf]; exact (L.pcall_pc M h u).2
  ext _ _ _ _ _ hx herr := L.X_ext hL hx herr

/-- **The `try_call` contract of the linked machine at depth `M`** for an activation of `g`: at
a `try_call` of a function of `P` (`bl`, or `blr` of the address of a declared one) the plain
call's contract (`calleeOk`; `csem` defines a `try_call` only where the callee returns at least
its results); at a `try_call` of an extern outside `P` the base's. -/
theorem calleeTryOk (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F G : BitVec 64 → Prop} {ra : BitVec 64} {s w₀ : Arm.ArmState}
    (he : L.MachEntry κ M g F G ra s w₀) :
    CalleeTryOkG F (κ M g) G s (CallAt (L.A g).fa (L.A g).base) (L.X κ M g F) (L.hooks M)
      (L.A g).vcp.TrySite (GotV (L.A g).vcp) := by
  intro ctx info ti hsite
  cases hd : info.dest with
  | sym n =>
    have hdest := hd
    cases hpf : L.P.func? n with
    | some h =>
      exact calleeTryOkG_of_call (S := fun i t => i = info ∧ t = ti)
        (fun ctx' i t ⟨e1, _⟩ => e1 ▸ (L.calleeOk hL hκ ih hg he).os ctx' info hsite.callSite)
        (fun _ _ _ h => callAt_tryCall_call h)
        (fun i t ⟨_, e2⟩ => e2 ▸ trySite_clobberAll (hL.compiled g hg).alloc hsite)
        ctx info ti ⟨rfl, rfl⟩
    | none =>
      have hb : L.BaseDest (destOf info) := .inr ⟨n, by simp [destOf, hdest], hpf⟩
      intro c wh ops regs i' t w outs w' s' _ _ _ hops hst hasg _ hsw hal herr hsem hex
      obtain ⟨d, us, ds⟩ := info
      simp only at hdest
      subst hdest
      have hsem' : csem F ctx L.Xb (.tryCall ⟨.sym n, us, ds⟩ ti) (useVals ops regs t) w =
          some (outs, w', .goto ti.handlers.length) := by
        rw [← csemV_sub hsem]; simp [csem, L.X_base hpf _ _ F]
      obtain ⟨ic, rfl, hasg'⟩ := (assign_call_tryCall _ regs).2 ti i' hasg
      obtain ⟨us', ds', hic⟩ := assign_call_sym hasg'
      cases hic
      have hex' : callExec L.Hb (.tryCall ⟨.sym n, us', ds'⟩ ti) t = some s' := by
        simp only [callExec] at hex ⊢
        rw [← L.hooks_base (M := M) (.inr ⟨n, rfl, hpf⟩) t (fun h => by cases h)]
        exact hex
      exact hL.baseTry g hg F ctx _ ti ⟨hsite, hb⟩ c wh ops regs _ t w outs w' s' hops hst hasg
        hsw hal herr hsem' hex'
  | reg r =>
    obtain ⟨tv, Lu, Ld, hinfo, -⟩ :=
      hL.blrRegs g hg info hsite.callSite (fun n => by rw [hd]; simp)
    subst hinfo
    intro c wh ops regs i' t w outs w' s' hK hD hG hops hst hasg hP hsw hal herr hsem hex
    have hcl := trySite_clobberAll (hL.compiled g hg).alloc hsite
    have hopsC : (MInst.call ⟨.reg (.vreg tv .int), retPairs Lu, callDefs Ld⟩).operands = .ok ops := by
      rw [← operands_tryCall_call _ ti]; exact hops
    have hops1 := hopsC
    rw [operands_call_reg] at hops1
    cases hops1
    obtain ⟨hsz', hloc, -, -⟩ := checkStatic_facts hst
    obtain ⟨r0, hregs0⟩ := callRegs_eq_reg (regs := regs)
      (by have := hsz'; simp only [Array.size_map] at this ⊢; simpa using this)
      (fun p hp r hr => (hloc p hp).2 r hr)
    obtain ⟨n0, rfl, hn0, -⟩ : ∃ n, r0 = .x n ∧ n < 29 ∧ n ≠ 16 := by
      have hmem : (tgtOp tv, Loc.reg r0) ∈
          (((tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray).zip (regs.map Loc.reg)).toList := by
        simp [Array.toList_zip, Array.toList_map, hregs0]
      obtain ⟨n, hn, h29, h16, -⟩ := locOk_int (hloc _ hmem).1
      exact ⟨n, hn, h29, h16⟩
    obtain ⟨ic, rfl, hasg'⟩ := (assign_call_tryCall _ regs).2 ti i' hasg
    obtain ⟨r1, us', ds', hr1, hic⟩ := assign_call_reg hasg'
    cases hic
    have h0 : regs[0]? = some (.x n0) := by
      rw [← Array.getElem?_toList, hregs0]; rfl
    rw [h0] at hr1
    cases hr1
    have hc := hL.compiled g hg
    obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets hc.layout
    have htgt : blrTarget t = some (lo64 (regVal t (.x n0))) := by
      obtain ⟨j, x, tt, hj, hx, hpc⟩ := hP
      simp only [MInst.callInsn?, Option.some.injEq] at hx
      subst hx
      rw [lo64_regVal_x]
      exact blrTarget_of hc.layout hlm hj hn0 hpc
        (fun k wd hk => hL.imgCode g hg t (fun a ha => (hG a (he.imgG a ha)).trans (he.imgS a ha)) k wd hk)
    have huv := call_useVals_reg (tv := tv) (s := t) hregs0
    cases hs : symCallee L.Xb L.P (lo64 (regVal t (.x n0))) with
    | none =>
      have hb : (blrTarget t).bind (symCallee L.Xb L.P) = none := by rw [htgt]; exact hs
      have hsem' : csem F ctx L.Xb (.tryCall ⟨.reg (.vreg tv .int), retPairs Lu, callDefs Ld⟩ ti)
          (useVals (tgtOp tv :: (retOps Lu ++ callDefOps Ld)).toArray regs t) w =
          some (outs, w', .goto ti.handlers.length) := by
        rw [← csemV_sub hsem, huv]; simp [csem, L.X_none hs]
      have hex' : callExec L.Hb (.tryCall ⟨.reg (.x n0), us', ds'⟩ ti) t = some s' := by
        simp only [callExec] at hex ⊢
        rw [← L.hooks_base (M := M) (.inl rfl) t (fun _ => hb)]
        exact hex
      exact hL.baseTry g hg F ctx _ ti ⟨hsite, .inl rfl⟩ c wh _ regs _ t w outs w' s' hops hst
        hasg hsw hal herr hsem' hex'
    | some h =>
      exact calleeTry_at ((L.calleeOk hL hκ ih hg he).os ctx _ hsite.callSite)
        (fun _ _ h => callAt_tryCall_call h) hcl hK hD hG hops hst hasg hP hsw hal herr hsem hex

theorem find_sym (hL : L.Ok) (n : String) :
    (∀ h, L.P.func? n = some h → L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == L.Xb.sym n 0) = some h) ∧
    (L.P.func? n = none → L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == L.Xb.sym n 0) = none) := by
  constructor
  · intro h hpf
    cases hf : L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == L.Xb.sym n 0) with
    | none =>
      obtain ⟨hh, rfl⟩ := Clif.Program.func?_some hpf
      have := List.find?_eq_none.mp hf h hh
      simp at this
    | some h' =>
      have hh' := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [beq_iff_eq] at he
      have := hL.symInj h' hh' n he
      subst this
      rw [func?_of_mem hL.names hh'] at hpf
      cases hpf; rfl
  · intro hn
    cases hf : L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == L.Xb.sym n 0) with
    | none => rfl
    | some h' =>
      have hh' := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [beq_iff_eq] at he
      have := hL.symInj h' hh' n he
      subst this
      rw [func?_of_mem hL.names hh'] at hn
      cases hn

theorem lo64_ofX (x : BitVec 64) : lo64 (ofX x) = x := by
  simp only [lo64, ofX]
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

/-- **A call of a function `h` of `P` that `g` declares, from a world of `g`** (the callee's
run at depth `M`, `crun M`, returning): `progX` is defined and gives the callee's CLIF results
and memory in `g`'s relation. -/
theorem progResult (hL : L.Ok) [hR : L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g h : Clif.Function}
    (hg : g ∈ L.P.funcs) (hh : h ∈ L.P.funcs)
    (hcallee : L.Callee g h) {F : BitVec 64 → Prop}
    (himgF : ∀ a, L.Img a → F a) {c : BitVec 64}
    (hroom : κ M g ≤ c.toNat) (hdead : ∀ a, StackBelow (κ M g) c a → F a ∧ ¬ L.Img a)
    (halign : c.toNat % 16 = 0)
    {sl : List (Clif.SlotId × Nat)} {cm : Clif.Mem} {w : Arm.ArmState} {args : List CV}
    {vals rvals : List Clif.Val} {cm' : Clif.Mem} {cs : Clif.State}
    (hargs : ArgsAt h.sig vals args w) (hsav : StackArgsAvoid F h.sig vals w)
    (hmr : RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
      g c sl cm w)
    (hpl : L.NeedSlots → L.PlaceAt cm c) (hinit : Clif.initState L.P h.name vals cm = .ok cs)
    (hret : L.crun M cs = .returned rvals cm') :
    ∃ outs w', L.progX κ M F h args w = some (outs, w') ∧ outs.length = h.sig.returns.length ∧
      PrefixHold rvals outs ∧
      RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
        g c sl cm' w' := by
  have hpf := func?_of_mem hL.names hh
  have hM : 0 < M := by
    cases M with
    | zero => exact absurd hret (hR.zero cs rvals cm')
    | succ M => omega
  obtain ⟨Nr, hretN⟩ := hR.runs M cs _ hret (.inl ⟨_, _, rfl⟩)
  obtain ⟨⟨hmemR0, hslot, hout⟩, hsp, herrw⟩ := hmr
  have hroom' : frameDrop (L.A h).af + κ (M - 1) h ≤ (spv w).toNat := by
    rw [hsp]; have := L.budget_step hκ hM hg hcallee; omega
  have hdead' : ∀ a, StackBelow (frameDrop (L.A h).af + κ (M - 1) h) (spv w) a →
      F a ∧ ¬ L.Img a := fun a ha =>
    hdead a (by rw [← hsp]; exact stackBelow_mono ha (L.budget_step hκ hM hg hcallee))
  have hib : ((RAFrame.compute (L.A h).vcp (L.A h).rf).intBase = 0 ∧
      (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves) ∨ L.NeedNI := by
    by_cases h0 : (RAFrame.compute (L.A h).vcp (L.A h).rf).intBase = 0
    · by_cases h1 : (RAFrame.compute (L.A h).vcp (L.A h).rf).size = (L.A h).af.frameSize - clobberBytes (L.A h).af.saves
      · exact .inl ⟨h0, h1⟩
      · exact .inr ⟨g, hg, h, hcallee, .inr h1⟩
    · exact .inr ⟨g, hg, h, hcallee, .inl h0⟩
  have hplw : L.NeedSlots → L.PlaceAt cm (spv w) := fun hN => by rw [hsp]; exact hpl hN
  obtain ⟨us, outsV, wf, hus, hlen, hhold, hmemR, -, hcall, -⟩ :=
    L.progCall hL hM (ih hM) hpf ⟨g, hg, hcallee⟩ hib himgF herrw (by rw [hsp]; exact halign)
      hroom' hdead' (hκ.2 _ h hh) hmemR0 hargs hsav hplw hinit hret
  obtain ⟨kc, hc_eq, hc_ret⟩ := hcall _ (L.callerOk_canon hL hh himgF args w)
  have hcond : L.Cond κ M F h args w ∧ Arm.r .ERR (L.pcall M h (L.canon h args w)) = .None := by
    refine ⟨⟨hM, herrw, by rw [hsp]; exact halign, hroom', hdead', vals, cm, cs, rvals, cm',
      hmemR0, hargs, hsav, hplw, hinit, hret⟩, ?_⟩
    rw [hc_eq, r_set_program]; exact hc_ret.ret.err
  have hspT : spv (L.pcall M h (L.canon h args w)) = spv w := by
    rw [hc_eq]
    simp only [spv]
    rw [r_set_program]
    have := hc_ret.ret.sp
    simp only [spv] at this
    rw [this, r_enterAt _ _ (by simp) (by simp)]
    exact (L.callerOk_canon hL hh himgF args w).world.1 _ (by simp [Masked])
  have hce := clifEntry_initState (f := h) hpf hinit
  have hlr : rvals.length ≤ h.sig.returns.length := by
    have hrt := Clif.runLoop_returned_tys hL.free Nr cs rvals cm' (runInv_entry hh hce) hretN
    have hbot : cs.bottom = h := by simp [Clif.State.bottom, hce.callers, hce.func]
    rw [hbot] at hrt
    have := congrArg List.length hrt
    simp only [List.length_map, Clif.AbiParam.tys] at this
    rw [this]; exact Nat.le_refl _
  refine ⟨_, _, by rw [progX, if_pos hcond], ?_, ⟨by simpa using hlr, fun j v x hv hx => ?_⟩,
    ⟨⟨⟨fun a b hv hb => ?_, hmemR.valid, hmemR.symbols⟩, ?_, ?_⟩, ?_, hcond.2⟩⟩
  · rw [List.length_map, List.length_range]
  · -- the results
    have hjr : j < rvals.length := (List.getElem?_eq_some_iff.mp hv).1
    have hju : j < us.length := by have := hhold.1; omega
    simp only [List.getElem?_map, List.getElem?_range (by omega : j < h.sig.returns.length),
      Option.map_some, Option.some.injEq] at hx
    subst hx
    have hus_j : us[j]? = some ((us[j]'hju).1, Reg.x j) := by
      have := congrArg (·[j]?) hus
      simp only [List.getElem?_map, List.getElem?_range hju, List.getElem?_eq_getElem hju,
        Option.map_some, Option.some.injEq, retX_lt hjr] at this
      rw [List.getElem?_eq_getElem hju, ← this]
    have hoj : outsV[j]? = some (outsV[j]'(by omega)) := List.getElem?_eq_getElem _
    rw [hc_eq, regVal_set_program, hc_ret.regs j _ _ _ hus_j hoj]
    exact hhold.2 j v _ hv hoj
  · -- the bytes of the live allocations
    rw [← hmemR.bytes a b hv hb]
    simp only [Arm.read_mem, Arm.read_store]
    rw [hc_eq, mem_set_program, hc_ret.mem _ (by simpa using (hmemR.valid a 1 hv).2 0 (by omega))]
  · simpa [Rel.slotReg, hspT] using hslot
  · -- the caller's outgoing area: the callee's run creates no allocation there
    by_cases hib0 : (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase = 0
    · rw [hib0]; exact outRel_zero _ _ _
    · refine ⟨hout.1, by rw [hspT]; exact hout.2.1, fun a n hv k hk j hj => ?_⟩
      rw [hspT]
      by_cases hN : L.NeedSlots
      · exact hout.2.2 a n (Clif.runLoop_allocs hL.free (hL.baseKeepsAllocs hN) Nr cs rvals cm'
          (runInv_entry hh hce) (Clif.initState_allocInv hinit) hretN a n hv) k hk j hj
      have hsl : h.slots = [] := Classical.byContradiction fun hne =>
        hN ⟨g, hg, h, hcallee, hne⟩
      obtain ⟨-, pl, hcs⟩ := initState_noSlots hpf hsl hinit
      have hv0 := runLoop_valid hL.free (hL.baseNoAlloc ⟨g, hg, hib0⟩) (L.slotFree hN) Nr
        cs rvals cm' (runInv_entry hh hce)
        (fun hkk => by
          have ⟨k0, hk0, hnk⟩ := hkk
          refine ⟨(hL.indScope k0 hk0 hnk).keep, fun h' hh' hs' => hL.addrSlots hN ⟨g, hg, hib0⟩ hkk h' hh' ?_⟩
          rw [hcs] at hs'; simpa [hmemR0.symbols] using hs') hretN a n hv
      rw [hcs] at hv0
      exact hout.2.2 a n hv0 k hk j hj
  · rw [hspT, hsp]

/-- An extern of `envOf`: the base's outside `P`, or (for a function of `P` that `g` may reach)
the linked environment's, returning only from a memory whose oracle has `c` (when program
callees have slots). -/
theorem envOf_some {M : Nat} {g : Clif.Function} {c : BitVec 64} {n : String}
    {G : List Clif.Val → Clif.Mem → Clif.Outcome} (h : (L.envOf M g c).extern n = some G) :
    (L.P.func? n = none ∧ L.base.extern n = some G) ∨
    (∃ h', L.P.func? n = some h' ∧ L.MayCall g n ∧ ∃ G0,
      (Clif.linkEnvR L.P L.base (L.crun M)).extern n = some G0 ∧
      ∀ vals cm rv cm', G vals cm = .returned rv cm' →
        (L.NeedSlots → L.PlaceAt cm c) ∧ G0 vals cm = .returned rv cm') := by
  simp only [envOf] at h
  split at h
  · cases h
  · rename_i hn
    cases hpf : L.P.func? n with
    | none =>
      rw [if_neg (by simp [hpf]), Clif.linkEnvR_none hpf] at h
      exact .inl ⟨rfl, h⟩
    | some h' =>
      rw [if_pos (by simp [hpf])] at h
      refine .inr ⟨h', rfl, Classical.byContradiction fun hd => hn ⟨by simp [hpf], hd⟩, ?_⟩
      cases hG0 : (Clif.linkEnvR L.P L.base (L.crun M)).extern n with
      | none => rw [hG0] at h; cases h
      | some G0 =>
        rw [hG0] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨G0, rfl, fun vals cm rv cm' hr => ?_⟩
        dsimp only at hr
        by_cases hp : L.NeedSlots → L.PlaceAt cm c
        · rw [if_pos hp] at hr; exact ⟨hp, hr⟩
        · rw [if_neg hp] at hr; cases hr

/-- An extern of `envOf` called from a memory whose oracle has `c` is `envR`'s. -/
theorem envOf_envR {M : Nat} {g : Clif.Function} {c : BitVec 64} {n : String}
    (vals : List Clif.Val) {cm : Clif.Mem} (hpl : L.NeedSlots → L.PlaceAt cm c) :
    ((L.envOf M g c).extern n).map (· vals cm) = ((L.envR M g).extern n).map (· vals cm) := by
  simp only [envOf, envR]
  split
  · rfl
  · split
    · cases (Clif.linkEnvR L.P L.base (L.crun M)).extern n with
      | none => rfl
      | some G0 => simp only [Option.map_some, if_pos hpl]
    · rfl

theorem envOf_keeps (hL : L.Ok) [hR : L.CrunOk] {M : Nat} {g : Clif.Function} {c : BitVec 64}
    (hk : Opt.EnvKeepsSymbols L.base) : Opt.EnvKeepsSymbols (L.envOf M g c) := by
  intro n G hG vals m rvals m' hr
  rcases L.envOf_some hG with ⟨hpf, hb⟩ | ⟨_, _, _, G0, h, hG0⟩
  · have hl : (Clif.linkEnvR L.P L.base (L.crun M)).extern n = some G := by
      rw [Clif.linkEnvR_none hpf]; exact hb
    exact Clif.linkEnvR_keeps (hR.runs M) hL.free hk n G hl vals m rvals m' hr
  · exact Clif.linkEnvR_keeps (hR.runs M) hL.free hk n G0 h vals m rvals m'
      (hG0 vals m rvals m' hr).2

/-- **The external contract of an activation of `g` at depth `M`** under its environment
(`envOf`: the linked environment, program callees running at most `M` steps): the base
environment's for the externs outside `P`, and for a function of `P` the linked machine's call
from the canonical state (from the linking statement at depth `M - 1`). -/
theorem xCallsOk (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F : BitVec 64 → Prop} (himgF : ∀ a, L.Img a → F a) {c : BitVec 64}
    (hroom : κ M g ≤ c.toNat)
    (hdead : ∀ a, StackBelow (κ M g) c a → F a ∧ ¬ L.Img a) (halign : c.toNat % 16 = 0) :
    XCallsOk (L.envOf M g c) (g.externs.map (·.2))
      (RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
        g c) (L.X κ M g F) := by
  intro ext hin gsem sl cm w d uses args vals rvals cm' hgs hd hargs hmr hret hrl
  rcases L.envOf_some hgs with ⟨hpf, hgs⟩ | ⟨h, hpf, hdecl, G0, hgs, hG0⟩
  · obtain ⟨outs, w', hx, h1, h2, h3⟩ := hL.baseX g hg F (L.A g).af.slotBase
      (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase c ext
      (List.mem_filter.mpr ⟨hin, by simp [hpf]⟩) gsem sl cm w d uses args vals rvals cm' hgs hd
      hargs hmr hret hrl
    refine ⟨outs, w', ?_, h1, h2, h3⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, -, rfl⟩
    · rw [L.X_base hpf _ _ F]; exact hx
    · rw [L.X_none (by
        show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 (ofX (L.Xb.sym ext.name 0))) = none
        rw [lo64_ofX]; exact (L.find_sym hL ext.name).2 hpf)]
      exact hx
  · obtain ⟨hh, hname⟩ := Clif.Program.func?_some hpf
    have hsig := hL.declSig g hg ext hin h hpf
    obtain ⟨hpl, hret⟩ := hG0 _ _ _ _ hret
    rw [Clif.linkEnvR_some hpf] at hgs
    cases hgs
    -- the callee's whole-program run
    simp only at hret
    cases hinit : Clif.initState L.P ext.name vals cm with
    | trap c' => rw [hinit] at hret; cases hret
    | stuck m' => rw [hinit] at hret; cases hret
    | ok cs =>
    rw [hinit] at hret
    simp only at hret
    rw [hsig] at hargs
    have hout := hmr.1.2.2
    have hsp := hmr.2.1
    -- the stack-passed arguments are in the caller's outgoing area, outside `F`
    have hsav : StackArgsAvoid F h.sig vals w := by
      intro off v hm k hk
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      rw [List.getElem?_zip_eq_some] at hi
      obtain ⟨hli, hvi⟩ := hi
      have hty := (clifEntry_initState (f := h) (by rw [hname]; exact hpf)
        (by rw [hname]; exact hinit)).sig
      obtain ⟨p, hp⟩ : ∃ p, h.sig.params[i]? = some p := by
        have := congrArg (·[i]?) hty
        simp only [List.getElem?_map, hvi, Option.map_some] at this
        cases hp : h.sig.params[i]? with
        | none => rw [hp] at this; cases this
        | some p => exact ⟨p, rfl⟩
      have hvp : v.ty = p.ty := by
        have := congrArg (·[i]?) hty
        simp only [List.getElem?_map, hvi, hp, Option.map_some, Option.some.injEq] at this
        exact this
      have hfit := hL.outFits g hg ext hin (by simp [hpf]) i off p (by rw [hsig]; exact hli)
        (by rw [hsig]; exact hp)
      rw [hvp] at hk
      rw [add_ofNat_add]
      have hav : Avoids F (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase (spv w) := hout.2.1
      exact hav (off + k) (by omega)
    rw [← hname] at hinit
    obtain ⟨outs, w', hx, hol, hho, hmr'⟩ :=
      L.progResult hL hκ ih hg hh (.inr (.inl ⟨ext, hin, hpf⟩)) himgF hroom hdead halign hargs hsav
        hmr hpl hinit hret
    refine ⟨outs, w', ?_, by rw [hol, hsig], hho, hmr'⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, hcol, rfl⟩
    · rw [L.X_prog hpf]; exact hx
    · have hs : symCallee L.Xb L.P (lo64 (ofX ((L.X κ M g F).sym ext.name 0))) = some h := by
        show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 (ofX (L.Xb.sym ext.name 0))) = some h
        rw [lo64_ofX]; exact (L.find_sym hL ext.name).1 h hpf
      have hto : L.IndTo g h := by
        refine ⟨by rw [hname]; exact hdecl, ?_⟩
        rcases hdecl with hdn | ⟨-, -, hall⟩
        · exact .inl ⟨by rw [hname]; exact hdn, ext, hin, hname.symm, hcol⟩
        · obtain ⟨sig, hs, hm⟩ := hall h hpf
          exact .inr ⟨sig, hs, hm, hm.returns_length⟩
      rw [L.X_ind hs, if_pos ⟨hto, argsAt_regLocs hargs⟩]
      exact hx

/-- **The indirect-call contract of an activation of `g` at depth `M`** under its environment: an
indirect call reaching an extern outside `P` is the base's; one reaching a function of `P` that
`g` may reach (`MayCall`: declared or not) is, the call-site signature matching the callee's
(`envOf`'s `sigOf`), the linked machine's call from the canonical state (its parameters are in
registers, `indSig`; a call-site signature matching it passes them in the same registers,
`IndSigMatch.paramBytes`). -/
theorem xCallsIndOk (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) {g : Clif.Function}
    (hg : g ∈ L.P.funcs) {F : BitVec 64 → Prop} (himgF : ∀ a, L.Img a → F a) {c : BitVec 64}
    (hroom : κ M g ≤ c.toNat)
    (hdead : ∀ a, StackBelow (κ M g) c a → F a ∧ ¬ L.Img a) (halign : c.toNat % 16 = 0) :
    XCallsIndOk (L.envOf M g c) (indSigs g)
      (RelW ⟨F, L.syms, (L.A g).af.slotBase, (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase⟩
        g c) (L.X κ M g F) := by
  intro sig hsig n gsem sl cm w u args vals rvals cm' hgs hsg hu hargsS hmr hret hrl hty
  rcases L.envOf_some hgs with ⟨hpf, hgs⟩ | ⟨h, hpf, hdecl, G0, hgs, hG0⟩
  · have hs : symCallee L.Xb L.P (lo64 u) = none := by
      show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 u) = none
      rw [hu]; exact (L.find_sym hL n).2 hpf
    obtain ⟨outs, w', hx, h1, h2, h3⟩ := hL.baseXI g hg F (L.A g).af.slotBase
      (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase c sig hsig n gsem sl cm w u args vals rvals
      cm' hgs (fun _ h => nomatch h) hu hargsS hmr hret hrl hty
    exact ⟨outs, w', by rw [L.X_none hs]; exact hx, h1, h2, h3⟩
  · obtain ⟨hh, hname⟩ := Clif.Program.func?_some hpf
    subst hname
    have hnf : ¬ Clif.IndFree g := fun hif => by
      rw [indSigs_nil_of_indFree hif] at hsig; cases hsig
    have hdeclS := hL.indSig g hg hnf
    have hs : symCallee L.Xb L.P (lo64 u) = some h := by
      show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 u) = some h
      rw [hu]; exact (L.find_sym hL h.name).1 h hpf
    obtain ⟨hpl, hret⟩ := hG0 _ _ _ _ hret
    rw [Clif.linkEnvR_some hpf] at hgs
    cases hgs
    simp only at hret
    cases hinit : Clif.initState L.P h.name vals cm with
    | trap c' => rw [hinit] at hret; cases hret
    | stuck m' => rw [hinit] at hret; cases hret
    | ok cs =>
    rw [hinit] at hret
    simp only at hret
    have hce := clifEntry_initState (f := h) hpf hinit
    have hvl : vals.length = h.sig.params.length := by
      have := congrArg List.length hce.sig
      simpa using this
    -- the call site's signature matches `h`'s (`Clif.callExternAt` checks it against `sigOf`)
    have hm : IndSigMatch sig h :=
      hsg h.sig (by simp only [envOf, Clif.linkEnvR_sigOf, hpf, Option.map_some])
    obtain ⟨⟨bytes, hb, hb8⟩, hsr⟩ := hdeclS h hh hdecl (.inl ⟨sig, hsig, hm⟩)
    have hall : AllHold vals args :=
      (argsAt_iff_of_regs (hm.paramBytes.trans hb) hb8 hargsS.1).mp hargsS
    have hargs : ArgsAt h.sig vals args w := (argsAt_iff_of_regs hb hb8 hvl).mpr hall
    have hsav : StackArgsAvoid F h.sig vals w := by
      intro off v hm
      obtain ⟨r, hr⟩ := (locsOf_small hb hb8).2 _ (List.of_mem_zip hm).1
      cases hr
    obtain ⟨outs, w', hx, hol, hho, hmr'⟩ :=
      L.progResult hL hκ ih hg hh (.inr (.inr ⟨hh, hdecl⟩)) himgF hroom hdead halign hargs hsav
        hmr hpl hinit hret
    refine ⟨outs, w', ?_, ?_, hho, hmr'⟩
    · rw [L.X_ind hs, if_pos ⟨⟨hdecl, .inr ⟨sig, hsig, hm, hm.returns_length⟩⟩,
        argsAt_regLocs hargs⟩]
      exact hx
    · rw [hol]
      exact hm.returns_length

/-! ## Non-interference of the linked calls -/

theorem ty_bytes_mul (t : Clif.Ty) : t.bytes * 8 = t.width := by cases t <;> rfl

/-- Two worlds with the same `sp` holding the stack-passed arguments of a call agree on their
bytes. -/
theorem stackArgs_bytes {s : Clif.Signature} {vals : List Clif.Val} {w w' : Arm.ArmState}
    (h : StackArgsAt s vals w) (h' : StackArgsAt s vals w') (hsp : spv w' = spv w) :
    ∀ off v, (ArgLoc.stack off, v) ∈ (locsOf s).zip vals → ∀ k < v.ty.bytes,
      w'.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
        w.mem (spv w + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  intro off v hm k hk
  have e1 := h off v hm
  have e2 := h' off v hm
  simp only [spOf] at e1 e2
  change (Arm.read_mem_bytes v.ty.bytes (spv w + BitVec.ofNat 64 off) w).setWidth v.ty.width =
    v.bits at e1
  change (Arm.read_mem_bytes v.ty.bytes (spv w' + BitVec.ofNat 64 off) w').setWidth v.ty.width =
    v.bits at e2
  rw [hsp] at e2
  have e := congrArg (BitVec.setWidth (v.ty.bytes * 8)) (e2.trans e1.symm)
  have hle : v.ty.bytes * 8 ≤ v.ty.width := Nat.le_of_eq (ty_bytes_mul v.ty)
  rw [BitVec.setWidth_setWidth_of_le _ hle, BitVec.setWidth_setWidth_of_le _ hle,
    BitVec.setWidth_eq, BitVec.setWidth_eq] at e
  exact read_mem_bytes_bytes _ _ _ _ e k hk

/-- `StackArgsAvoid` depends on the argument values only through their types. -/
theorem stackArgsAvoid_tys {F : BitVec 64 → Prop} {s : Clif.Signature} {vals vals' : List Clif.Val}
    {w : Arm.ArmState} (h : StackArgsAvoid F s vals w) (hty : vals'.map (·.ty) = vals.map (·.ty)) :
    StackArgsAvoid F s vals' w := by
  intro off v hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  rw [List.getElem?_zip_eq_some] at hi
  obtain ⟨hl, hv⟩ := hi
  have e := congrArg (·[i]?) hty
  simp only [List.getElem?_map, hv, Option.map_some] at e
  cases hv1 : vals[i]? with
  | none => rw [hv1] at e; cases e
  | some v1 =>
    rw [hv1] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have := h off v1 (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hl, hv1⟩⟩)
    rwa [← e] at this

/-- The canonical states of a call from two worlds have the same parameter registers. -/
theorem regVal_canon_eq (hL : L.Ok) {h : Clif.Function} (hh : h ∈ L.P.funcs) {args : List CV}
    (hlen : args.length = (regLocs h.sig).length) (w w' : Arm.ArmState) :
    ∀ r ∈ regLocs h.sig, regVal (L.canon h args w') r = regVal (L.canon h args w) r := by
  intro r hr
  obtain ⟨hnd, harg, -⟩ := hL.argRegs h hh
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
  have hjl : j < args.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
  rw [L.regVal_canon _ _ _ (harg r hr), L.regVal_canon _ _ _ (harg r hr),
    placeArgs_regVal _ _ _ hnd harg hj (List.getElem?_eq_getElem hjl),
    placeArgs_regVal _ _ _ hnd harg hj (List.getElem?_eq_getElem hjl)]

/-- The canonical state of a call is related to the caller's CLIF memory. -/
theorem memRel_canon {F : BitVec 64 → Prop} (himgF : ∀ a, L.Img a → F a) {cm : Clif.Mem}
    {w : Arm.ArmState} (hm : MemRel F L.syms cm w) (h : Clif.Function) (args : List CV) :
    MemRel F L.syms cm (L.canon h args w) := by
  refine ⟨fun a b hv hb => ?_, hm.valid, hm.symbols⟩
  rw [← hm.bytes a b hv hb]
  simp only [Arm.read_mem, Arm.read_store]
  rw [L.mem_canon, mem_withImg, if_neg]
  intro hi
  exact (hm.valid a 1 hv).2 0 (by omega) (by simpa using himgF _ hi)

/-- **Non-interference of a call of a function `h` of `P`** that `g` declares (when the linking
needs it): from two worlds that agree outside `Z ⊇ F`, related to the same CLIF memory, with the
arguments where `h`'s ABI puts them in both, on which the callee's run (`crun M`) returns,
the two calls (`progX`) give the same results and worlds that agree outside `Z`. The callee's
budget holds its stack probes (`hpb`, #581: `progCall`). -/
theorem progX_ni (hL : L.Ok) [hR : L.CrunOk] (hN : L.NeedNI) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1))
    {g h : Clif.Function} (hg : g ∈ L.P.funcs) (hh : h ∈ L.P.funcs)
    (hcallee : L.Callee g h) (hpb : probeBelow (L.A h).af ≤ κ (M - 1) h) {F Z : BitVec 64 → Prop}
    (himgF : ∀ a, L.Img a → F a) (hFZ : ∀ a, F a → Z a) {w w' : Arm.ArmState}
    (hsw : SameWorld Z w w') {cm : Clif.Mem} {vals : List Clif.Val} {args : List CV}
    (hm : MemRel F L.syms cm w) (hm' : MemRel F L.syms cm w') (ha : ArgsAt h.sig vals args w)
    (ha' : ArgsAt h.sig vals args w') {cs : Clif.State} {rvals : List Clif.Val} {cm' : Clif.Mem}
    (hpl : L.NeedSlots → L.PlaceAt cm (spv w)) (hinit : Clif.initState L.P h.name vals cm = .ok cs)
    (hrun : L.crun M cs = .returned rvals cm') {o o' : List CV}
    {x x' : Arm.ArmState} (hx : L.progX κ M F h args w = some (o, x))
    (hx' : L.progX κ M F h args w' = some (o', x')) : o = o' ∧ SameWorld Z x x' := by
  have hpf := func?_of_mem hL.names hh
  unfold progX at hx hx'
  split at hx
  case isFalse => cases hx
  rename_i hc
  split at hx'
  case isFalse => cases hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx hx'
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hx'
  obtain ⟨⟨hM, herr, hal, hroom, hdead, vals1, cm1, cs1, rvals1, cm1', -, -, hsav1, -, hinit1, -⟩,
    -⟩ :=
    hc
  have hty : vals.map (·.ty) = vals1.map (·.ty) := by
    rw [(clifEntry_initState hpf hinit).sig, (clifEntry_initState hpf hinit1).sig]
  have hsav := stackArgsAvoid_tys hsav1 hty
  obtain ⟨us, outs, wf, hus, hlen, hhold, -, hrs, hall, hni⟩ :=
    L.progCall hL hM (ih hM) hpf ⟨g, hg, hcallee⟩ (.inr hN) himgF herr hal hroom hdead hpb hm ha
      hsav hpl hinit hrun
  have hc0 := L.callerOk_canon hL hh himgF args w
  have hc1 := L.callerOk_canon hL hh himgF args w'
  have hsp' : spv w' = spv w := (hsw.1 _ (by simp [Masked])).symm
  obtain ⟨k, heq, hret⟩ := hall _ hc0
  obtain ⟨k', heq', hret'⟩ := hni hN Z (L.canon h args w') hFZ
    ((SameWorld.mono hFZ hc1.world).trans hsw.symm) hc1.img
    (L.regVal_canon_eq hL hh (argsAt_regLocs ha) w w') hc1.ra (L.memRel_canon himgF hm' h args)
    (fun off v hmz j hj => by
      rw [L.mem_canon, mem_withImg, if_neg (fun hi => hsav off v hmz j hj (himgF _ hi))]
      exact stackArgs_bytes ha.2.2 ha'.2.2 hsp' off v hmz j hj)
  -- the callee's declared results are among the defs of its return site
  have hsr : h.sig.returns.length ≤ us.length := by
    have hce := clifEntry_initState hpf hinit
    obtain ⟨Nr, hrunN⟩ := hR.runs M cs _ hrun (.inl ⟨_, _, rfl⟩)
    have hrt := Clif.runLoop_returned_tys hL.free Nr cs rvals cm' (runInv_entry hh hce) hrunN
    have hbot : cs.bottom = h := by simp [Clif.State.bottom, hce.callers, hce.func]
    rw [hbot] at hrt
    have e := congrArg List.length hrt
    simp only [List.length_map, Clif.AbiParam.tys] at e
    rw [← e]
    have := hhold.1
    omega
  have hrl : rvals.length = h.sig.returns.length := by
    have hce := clifEntry_initState hpf hinit
    obtain ⟨Nr, hrunN⟩ := hR.runs M cs _ hrun (.inl ⟨_, _, rfl⟩)
    have hrt := Clif.runLoop_returned_tys hL.free Nr cs rvals cm' (runInv_entry hh hce) hrunN
    have hbot : cs.bottom = h := by simp [Clif.State.bottom, hce.callers, hce.func]
    rw [hbot] at hrt
    have e := congrArg List.length hrt
    simpa only [List.length_map, Clif.AbiParam.tys] using e
  have hres : ∀ (u : Arm.ArmState) (kk : Nat) (Y : BitVec 64 → Prop) (G : BitVec 64 → Prop),
      ActRet (Arm.r .PC u + 4) Y G us outs wf (enterAt (L.A h) u)
        (runX (L.mach (M - 1) h) kk (enterAt (L.A h) u)) →
      ∀ j (hj : j < h.sig.returns.length),
        regVal (Arm.set_program (runX (L.mach (M - 1) h) kk (enterAt (L.A h) u)) u.program)
          (.x j) = outs[j]'(by omega) := by
    intro u kk Y G hr j hj
    have hju : j < us.length := by omega
    have hus_j : us[j]? = some ((us[j]'hju).1, Reg.x j) := by
      have := congrArg (·[j]?) hus
      simp only [List.getElem?_map, List.getElem?_range hju, List.getElem?_eq_getElem hju,
        Option.map_some, Option.some.injEq, retX_lt (by omega : j < rvals.length)] at this
      rw [List.getElem?_eq_getElem hju, ← this]
    rw [regVal_set_program, hr.regs j _ _ _ hus_j (List.getElem?_eq_getElem _)]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    rw [heq, heq', hres _ k _ _ hret j h1, hres _ k' _ _ hret' j h1]
  · rw [heq, heq']
    refine ⟨fun f hf => ?_, fun a ha => ?_, ?_⟩
    · rw [r_set_program, r_set_program]
      by_cases h29 : f = .GPR 29#5
      · subst h29
        have e1 := hret.ret.savedX 29 (by unfold calleeSavedX; decide)
        have e2 := hret'.ret.savedX 29 (by unfold calleeSavedX; decide)
        simp only [xreg] at e1 e2
        rw [show (BitVec.ofNat 5 29) = 29#5 from rfl] at e1 e2
        rw [e1, e2, r_enterAt _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
          hc0.world.1 _ hf, hc1.world.1 _ hf, hsw.1 _ hf]
      by_cases h31 : f = .GPR 31#5
      · subst h31
        have e1 := hret.ret.sp
        have e2 := hret'.ret.sp
        simp only [spv] at e1 e2
        rw [e1, e2, r_enterAt _ _ (by simp) (by simp), r_enterAt _ _ (by simp) (by simp),
          hc0.world.1 _ hf, hc1.world.1 _ hf, hsw.1 _ hf]
      rw [hret.fields f hf h29 h31, hret'.fields f hf h29 h31]
    · rw [mem_set_program, mem_set_program, hret.mem a (fun hf => ha (hFZ a hf)), hret'.mem a ha]
    · rw [program_set_program, program_set_program, L.program_canon, L.program_canon]
      exact hsw.2.2

/-- **Non-interference of the external semantics of an activation of `g`** at its calls (when
the linking needs it): the base externs' (`baseNI`), and for a function of `P` that `g` declares
`progX_ni` (a direct call has the arguments in the callee's ABI, its declaration having the
callee's signature, `declSig`; an indirect call's callee takes register arguments, `indSig`). -/
theorem xni (hL : L.Ok) [L.CrunOk] (hN : L.NeedNI) (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1))
    {g : Clif.Function} (hg : g ∈ L.P.funcs) {F : BitVec 64 → Prop}
    (himgF : ∀ a, L.Img a → F a) (c : BitVec 64) :
    XNI F L.syms (g.externs.map (·.2)) (indSigs g) c
      (CallLg (L.envOf M g c) (g.externs.map (·.2)) (indSigs g)) (L.X κ M g F) := by
  intro n sig vals cm args d uses Z w w' o x o' x' hlg hd hFZ hsw hm hm' hc1 hc2 hA hx hx'
  obtain ⟨hkind, G, rv, cm'', hG, hGo⟩ := hlg
  rcases L.envOf_some hG with ⟨hpf, hb⟩ | ⟨h, hpf, hdecl, G0, hGl, hG0⟩
  · have hbase := hL.baseNI hN g hg F c n sig vals cm args d uses Z w w' o x o' x'
      ⟨hpf, hkind, G, rv, cm'', hb, hGo⟩ hd hFZ hsw hm hm' hc1 hc2 hA
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, u, rfl, hu⟩
    · rw [L.X_base hpf] at hx hx'
      exact hbase hx hx'
    · have hs : symCallee L.Xb L.P (lo64 u) = none := by
        show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 u) = none
        rw [hu]; exact (L.find_sym hL n).2 hpf
      rw [L.X_none hs] at hx hx'
      exact hbase hx hx'
  · obtain ⟨hh, hname⟩ := Clif.Program.func?_some hpf
    subst hname
    obtain ⟨hpl, hGo⟩ := hG0 _ _ _ _ hGo
    have hplw : L.NeedSlots → L.PlaceAt cm (spv w) := fun hS => hc1 ▸ hpl hS
    rw [Clif.linkEnvR_some hpf] at hGl
    cases hGl
    simp only at hGo
    cases hinit : Clif.initState L.P h.name vals cm with
    | trap c' => rw [hinit] at hGo; cases hGo
    | stuck m' => rw [hinit] at hGo; cases hGo
    | ok cs =>
    rw [hinit] at hGo
    simp only at hGo
    have hce := clifEntry_initState (f := h) hpf hinit
    have hvl : vals.length = h.sig.params.length := by
      have := congrArg List.length hce.sig
      simpa using this
    have hcallee : L.Callee g h := .inr (.inr ⟨hh, hdecl⟩)
    have hAA : ArgsAt h.sig vals args w ∧ ArgsAt h.sig vals args w' := by
      rcases hA with ⟨⟨e', he', hen', hes⟩, h1, h2⟩ | ⟨hsig, h1, h2⟩
      · have := hL.declSig g hg e' he' h (by rw [hen']; exact hpf)
        rw [← hes, this] at h1 h2
        exact ⟨h1, h2⟩
      · have hnf : ¬ Clif.IndFree g := fun hif => by
          rw [indSigs_nil_of_indFree hif] at hsig; cases hsig
        have hdeclS := hL.indSig g hg hnf
        -- the call entered `h`: its parameter types are the call's signature's
        have hmatch : IndTyMatch sig h := by
          rcases hkind with ⟨e', he', hen', hes⟩ | ⟨-, hty⟩
          · have := hL.declSig g hg e' he' h (by rw [hen']; exact hpf)
            rw [← hes, this]
            rfl
          · exact hce.sig.symm.trans hty
        obtain ⟨⟨bytes, hb, hb8⟩, -⟩ := hdeclS h hh hdecl (L.indReach hpf hdecl hsig hmatch)
        have habi := (hL.subset g hg).indSigs sig hsig
        exact ⟨argsAt_of_tyMatch habi hmatch hb hb8 hvl h1, argsAt_of_tyMatch habi hmatch hb hb8 hvl h2⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, u, rfl, hu⟩
    · rw [L.X_prog hpf] at hx hx'
      exact L.progX_ni hL hN ih hg hh hcallee (hκ.2 _ h hh) himgF hFZ hsw hm hm' hAA.1 hAA.2 hplw
        hinit hGo hx hx'
    · have hs : symCallee L.Xb L.P (lo64 u) = some h := by
        show L.P.funcs.find? (fun h' => L.Xb.sym h'.name 0 == lo64 u) = some h
        rw [hu]; exact (L.find_sym hL h.name).1 h hpf
      rw [L.X_ind hs] at hx hx'
      split at hx
      · rename_i hif
        rw [if_pos hif] at hx'
        exact L.progX_ni hL hN ih hg hh hcallee (hκ.2 _ h hh) himgF hFZ hsw hm hm' hAA.1 hAA.2
          hplw hinit hGo hx hx'
      · cases hx

/-- The TLSDESC flags of an activation's external semantics are the base's. -/
theorem xTls (hL : L.Ok) (hN : L.NeedNI) {M : Nat} {g : Clif.Function} {F : BitVec 64 → Prop} :
    XTls F (L.X κ M g F) :=
  fun Z n w w' hFZ hsw => hL.baseTlsNI hN F Z n w w' hFZ hsw

end LinkSys

/-! ## The environment of an activation -/

theorem ofRes_congr {α : Type} {r : Clif.Res α} {k₁ k₂ : α → Clif.StepResult}
    (h : ∀ a, r = .ok a → k₁ a = k₂ a) : Clif.StepResult.ofRes r k₁ = Clif.StepResult.ofRes r k₂ := by
  cases r with
  | ok a => exact h a rfl
  | _ => rfl

theorem callCont_envEq {E₁ E₂ : Clif.Env} {p : Clif.Program} {t : Clif.State} {rest : List Clif.Stmt}
    {rs : List Clif.ValueId} {ext : Clif.ExtFunc} {vals : List Clif.Val}
    (h : p.func? ext.name = none →
      (E₁.extern ext.name).map (· vals t.mem) = (E₂.extern ext.name).map (· vals t.mem)) :
    Opt.callCont E₁ p t rest rs ext vals = Opt.callCont E₂ p t rest rs ext vals := by
  unfold Opt.callCont
  cases hp : p.func? ext.name with
  | some _ => rfl
  | none =>
    have e := h hp
    cases h1 : E₁.extern ext.name <;> cases h2 : E₂.extern ext.name <;>
      simp only [h1, h2, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at e ⊢
    rw [e]

theorem indCont_envEq {E₁ E₂ : Clif.Env} {p : Clif.Program} {t : Clif.State}
    {rest : List Clif.Stmt} {rs : List Clif.ValueId} {sig : Nat} {d : Clif.Signature} {a : Nat}
    {v : List Clif.Val} (hnames : E₁.names = E₂.names) (hsig : E₁.sigOf = E₂.sigOf)
    (h : p.funcs.find? (fun f => t.mem.symbols f.name == some a) = none →
      ∀ n ∈ E₁.names ++ p.externNames, t.mem.symbols n = some a →
        (E₁.extern n).map (· v t.mem) = (E₂.extern n).map (· v t.mem)) :
    Clif.indCont E₁ p t rest rs sig d a v = Clif.indCont E₂ p t rest rs sig d a v := by
  unfold Clif.indCont
  cases hf : p.funcs.find? (fun f => t.mem.symbols f.name == some a) with
  | some _ => rfl
  | none =>
    simp only
    congr 1
    unfold Clif.callExternAt
    rw [← hnames, hsig]
    cases hn : (E₁.names ++ p.externNames).find? (fun n => t.mem.symbols n == some a) with
    | none => rfl
    | some n =>
      have hq : t.mem.symbols n = some a := by simpa using List.find?_some hn
      have e := h hf n (List.mem_of_find?_eq_some hn) hq
      simp only [Clif.Res.ofOption_some, Clif.Res.ok_bind]
      cases h1 : E₁.extern n <;> cases h2 : E₂.extern n <;>
        simp only [h1, h2, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq,
          Clif.Res.ofOption_some, Clif.Res.ok_bind] at e ⊢
      rw [e]


namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem extern_mem {g : Clif.Function} {fn : Clif.FnRef} {e : Clif.ExtFunc}
    (h : g.extern? fn = some e) : e ∈ g.externs.map (·.2) :=
  mem_of_lookup h

/-- **The run invariant of an activation of `g` with stack pointer `c`**: its frame is a frame of
`g` (`LInv (P.only g)`), it runs in its own frame (no callers), and the slot-placement oracle has
`c` (when program callees have slots). -/
def ActInv (g : Clif.Function) (c : BitVec 64) (s : Clif.State) : Prop :=
  Clif.LInv (L.P.only g) s ∧ s.callers = [] ∧ (L.NeedSlots → L.PlaceAt s.mem c)

/-- **The run of `P.bare` from `g`'s activation calls from a memory whose oracle has `c`**: its
steps under `envOf` and under `envR` are the same. -/
theorem step_envOf {M : Nat} {g : Clif.Function} {c : BitVec 64} {s : Clif.State}
    (hP : Clif.LinkFree g) (hI : Clif.LFrame (L.P.only g) s.frame)
    (hpl : L.NeedSlots → L.PlaceAt s.mem c) :
    Clif.step (L.envOf M g c) L.P.bare s = Clif.step (L.envR M g) L.P.bare s := by
  have hPf : ∀ f ∈ (L.P.only g).funcs, Clif.LinkFree f := fun f hf => by
    simp only [Clif.Program.only, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hP
  have hx : ∀ (t : Clif.State) n vals, t.mem = s.mem →
      ((L.envOf M g c).extern n).map (· vals t.mem) = ((L.envR M g).extern n).map (· vals t.mem) :=
    fun t n vals htm => L.envOf_envR vals (by rw [htm]; exact hpl)
  have hcall : ∀ (t : Clif.State) ext vals rest rs, t.mem = s.mem →
      Opt.callCont (L.envOf M g c) L.P.bare t rest rs ext vals =
        Opt.callCont (L.envR M g) L.P.bare t rest rs ext vals :=
    fun t ext vals rest rs htm => callCont_envEq fun _ => hx t ext.name vals htm
  have hind : ∀ (t : Clif.State) rest rs sig d a v, t.mem = s.mem →
      Clif.indCont (L.envOf M g c) L.P.bare t rest rs sig d a v =
        Clif.indCont (L.envR M g) L.P.bare t rest rs sig d a v :=
    fun t rest rs sig d a v htm => indCont_envEq rfl rfl fun _ n _ _ => hx t n v htm
  rcases Clif.step_shape s with ⟨fn, args, et, hb, ht⟩ | ⟨callee, args, et, hb, ht⟩ |
    ⟨st, rest, sig, callee, args, hb, hi⟩ | hci
  · rw [Clif.step_try _ _ s hb ht, Clif.step_try _ _ s hb ht]
    exact ofRes_congr fun ⟨n, b, bc⟩ _ => ofRes_congr fun ⟨ext, vals⟩ _ =>
      hcall _ ext vals _ _ rfl
  · rw [Clif.step_tryInd _ _ s hb ht, Clif.step_tryInd _ _ s hb ht]
    exact ofRes_congr fun ⟨n, b, bc⟩ _ => ofRes_congr fun ⟨d, a, v⟩ _ => hind _ _ _ _ d a v rfl
  · rw [Clif.step_ind _ _ s hb hi, Clif.step_ind _ _ s hb hi]
    exact ofRes_congr fun ⟨d, a, v⟩ _ => hind _ _ _ _ d a v rfl
  · rw [Opt.step_eq_lift _ _ s hci, Opt.step_eq_lift _ _ s hci]
    cases hl : Opt.lstep s.frame s.mem with
    | call ext vals rs rest => exact hcall s ext vals rest rs rfl
    | tail ext vals => exact absurd hl (Clif.lstep_ne_tail hPf hI)
    | _ => rfl

/-- The run of `P.bare` under `linkEnvR` keeps `ActInv`: it stays in its frame
(`Clif.step_bare_callers`) and its externs keep (when program callees have slots) the oracle. -/
theorem actInv_step (hL : L.Ok) [hR : L.CrunOk] {M : Nat} {g : Clif.Function} (hg : g ∈ L.P.funcs) {c : BitVec 64}
    {s s1 : Clif.State} (hJ : L.ActInv g c s)
    (hs : Clif.step (Clif.linkEnvR L.P L.base (L.crun M)) L.P.bare s = .next s1) :
    L.ActInv g c s1 := by
  obtain ⟨hI, hc, hpl⟩ := hJ
  have hPf : ∀ f ∈ (L.P.only g).funcs, Clif.LinkFree f := fun f hf => by
    simp only [Clif.Program.only, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hL.free f hg
  have hc1 := Clif.step_bare_callers hPf hI.1 hc hs
  refine ⟨(Clif.step_next_linv hPf hI hs (fun _ h => by simp at h)).1, hc1, fun hN => ?_⟩
  obtain ⟨sps, hp⟩ := hpl hN
  refine ⟨sps, ?_⟩
  rcases Clif.step_next_cases hPf hI hs with ⟨-, -, ⟨hpl', -⟩ | ⟨n, G, vals, rv, hG, hr⟩⟩ |
    ⟨cc, hcc, -⟩ | ⟨cc, hcc, -⟩
  · rw [hpl', hp]
  · rw [Clif.linkEnvR_keepsPlace0 (hR.runs M) hL.free (hL.baseKeepsPlace hN) n G hG vals s.mem rv
      s1.mem (fun pl h => by rw [hp] at h; cases h; rfl) hr, hp]
  · rw [hc1] at hcc; cases hcc
  · rw [hc] at hcc; cases hcc

/-- A step of an activation of `g` under `envOf` that is not stuck is its step under
`linkEnvR` (`envOf` is `envR` there, a restriction of `linkEnvR`). -/
theorem step_envOf_link (hL : L.Ok) {M : Nat} {g : Clif.Function} (hg : g ∈ L.P.funcs)
    {c : BitVec 64} {s : Clif.State} (hJ : L.ActInv g c s) {r : Clif.StepResult}
    (hs : Clif.step (L.envOf M g c) L.P.bare s = r) (hr : ∀ m, r ≠ .stuck m) :
    Clif.step (Clif.linkEnvR L.P L.base (L.crun M)) L.P.bare s = r := by
  have hPf : ∀ f ∈ (L.P.only g).funcs, Clif.LinkFree f := fun f hf => by
    simp only [Clif.Program.only, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hL.free f hg
  rw [L.step_envOf (hL.free g hg) hJ.1.1 hJ.2.2] at hs
  exact step_of_restrict L.envR_restricts hPf hJ.1.1 hs hr

theorem runLoop_envOf (hL : L.Ok) [L.CrunOk] {M : Nat} {g : Clif.Function} (hg : g ∈ L.P.funcs)
    {c : BitVec 64} :
    ∀ (n : Nat) (s : Clif.State), L.ActInv g c s →
      Clif.runLoop (L.envOf M g c) L.P.bare n s = Clif.runLoop (L.envR M g) L.P.bare n s
  | 0, _, _ => rfl
  | n + 1, s, hJ => by
    rw [Clif.runLoop_succ', Clif.runLoop_succ', L.step_envOf (hL.free g hg) hJ.1.1 hJ.2.2]
    cases hs : Clif.step (L.envR M g) L.P.bare s with
    | next s1 =>
      have hs' := L.step_envOf_link hL hg hJ
        ((L.step_envOf (hL.free g hg) hJ.1.1 hJ.2.2).trans hs) (fun _ h => nomatch h)
      exact runLoop_envOf hL hg n s1 (L.actInv_step hL hg hJ hs')
    | _ => rfl

theorem reach_envOf (hL : L.Ok) [L.CrunOk] {M : Nat} {g : Clif.Function} (hg : g ∈ L.P.funcs)
    {c : BitVec 64} {cs s : Clif.State} (hr : Reach (L.envOf M g c) L.P.bare cs s)
    (hJ : L.ActInv g c cs) :
    Reach (Clif.linkEnvR L.P L.base (L.crun M)) L.P.bare cs s ∧ L.ActInv g c s := by
  induction hr with
  | refl => exact ⟨.refl _, hJ⟩
  | step hs _ ih =>
    have hs' := L.step_envOf_link hL hg hJ hs (fun _ h => nomatch h)
    obtain ⟨h1, h2⟩ := ih (L.actInv_step hL hg hJ hs')
    exact ⟨.step hs' h1, h2⟩

/-- The run premises of `P.bare` under `linkEnvR` are those under `envOf`. -/
theorem trapsExplicit_envOf (hL : L.Ok) [L.CrunOk] {M : Nat} {g : Clif.Function} (hg : g ∈ L.P.funcs)
    {c : BitVec 64} {cs : Clif.State} (hJ : L.ActInv g c cs)
    (h : TrapsExplicit (Clif.linkEnvR L.P L.base (L.crun M)) L.P.bare cs) :
    TrapsExplicit (L.envOf M g c) L.P.bare cs where
  stmt := fun s c st rest hr hs hb => by
    obtain ⟨hr', hJs⟩ := L.reach_envOf hL hg hr hJ
    exact h.stmt s c st rest hr' (L.step_envOf_link hL hg hJs hs (fun _ h => nomatch h)) hb
  tryCall := fun s c fn args et hr hs hb ht => by
    obtain ⟨hr', hJs⟩ := L.reach_envOf hL hg hr hJ
    exact h.tryCall s c fn args et hr' (L.step_envOf_link hL hg hJs hs (fun _ h => nomatch h)) hb ht
  tryCallInd := fun s c callee args et hr hs hb ht => by
    obtain ⟨hr', hJs⟩ := L.reach_envOf hL hg hr hJ
    exact h.tryCallInd s c callee args et hr'
      (L.step_envOf_link hL hg hJs hs (fun _ h => nomatch h)) hb ht
  indirect := fun s st rest sig callee args hr hb hi hst =>
    h.indirect s st rest sig callee args (L.reach_envOf hL hg hr hJ).1 hb hi hst
  tryIndirect := fun s callee args et hr hb ht hB =>
    h.tryIndirect s callee args et (L.reach_envOf hL hg hr hJ).1 hb ht hB

end LinkSys

/-! ## The induction -/

namespace LinkSys

variable (L : LinkSys)
variable {κ : Nat → Clif.Function → Nat}

theorem tlsOk_hooks {F F' : BitVec 64 → Prop} {K M : Nat} {g : Clif.Function}
    (h : TlsOk F K L.Xb L.Hb) : TlsOk F K (L.X κ M g F') (L.hooks M) := by
  cases M <;> exact ⟨h.pc, h.seq, h.flags⟩

/-- **The induction step**: the linking statement at depth `M` from the one at depth `M - 1`. -/
theorem thm_of (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) {M : Nat} (ih : 0 < M → L.Thm κ (M - 1)) : L.Thm κ M := by
  intro g hg F vals cs w₀ fuel rvals cm' hWE hrun
  have hc := hL.compiled g hg
  have hI : Clif.LInv (L.P.only g) cs := runInv_entry (by simp [Clif.Program.only]) hWE.clif
  have hJ : L.ActInv g (spv w₀) cs := ⟨hI, hWE.clif.callers, hWE.place⟩
  have hrun' : Clif.runLoop (L.envOf M g (spv w₀)) L.P.bare fuel cs = .returned rvals cm' := by
    rw [L.runLoop_envOf hL hg fuel cs hJ]; exact hrun
  have h := backend_correct_world_ni_pipeline (hL.subset g hg) hc
    (X := L.X κ M g F) (syms := L.syms)
    (env := L.envOf M g (spv w₀)) (K := κ M g) (F := F) (c := spv w₀) (hL.covered g hg)
    (L.xCallsOk hL hκ ih hg hWE.img hWE.room hWE.dead hWE.align)
    (L.xCallsIndOk hL hκ ih hg hWE.img hWE.room hWE.dead hWE.align)
    (fun n b hn => hL.symOk n b hn) rfl hWE.clif hWE.rel hWE.args
    (trapsExplicit_of_returned hrun') fuel
  obtain ⟨us, outs, wf, hus, hlen, hhold, hmem, hrs, hall, hni⟩ := h rvals cm' hrun'
  have hAE : ∀ G ra s w₀', L.MachEntry κ M g F G ra s w₀' →
      ActEntry (L.A g).vcp (L.A g).rf (L.A g).af (L.A g).fa (L.A g).fb (κ M g) F G (L.X κ M g F)
        (L.hooks M) (L.A g).base ra s w₀' := fun G ra s w₀' hME =>
    ⟨hME.abi, hME.stack, hME.gfree, hME.hF, L.calleeOk hL hκ ih hg hME,
      fun _ => L.calleeTryOk hL hκ ih hg hME,
      fun ht => L.tlsOk_hooks (hL.baseTls g hg (hasTls_of_vcode_pipeline hc ht) F (κ M g)), hME.body⟩
  refine ⟨us, outs, wf, hus, hlen, hhold, hmem, hrs, fun G ra s hME => hall (L.hooks M) G
    (L.A g).base ra s (hAE G ra s w₀ hME), fun hN D w₀' hrel' hsw hreg hstk G ra s hME => ?_⟩
  exact hni (L.xni hL hN hκ ih hg hWE.img (spv w₀)) (L.xTls hL hN) D w₀' hrel' hsw hreg hstk
    (L.hooks M) G
    (L.A g).base ra s (hAE G ra s w₀' hME)

/-- **The linking statement at every depth.** -/
theorem thm (hL : L.Ok) [L.CrunOk] (hκ : L.Budget κ) : ∀ M, L.Thm κ M
  | 0 => L.thm_of hL hκ fun h => absurd h (Nat.lt_irrefl 0)
  | M + 1 => L.thm_of hL hκ fun _ => thm hL hκ M

end LinkSys

/-! ## The callee runs -/

namespace LinkSys

variable (L : LinkSys)

/-- `L` with the default callee runs: at depth `M`, the whole-program run of at most `M` steps
(`Clif.linkEnvN`). -/
def std : LinkSys := L.withCrun fun M => Clif.runLoop L.base L.P M

/-- `L` with the callee runs of fuel `F` with at most `M` nested levels at depth `M`
(`Clif.runD`, `Clif.linkEnvD`). -/
noncomputable def peak (F : Nat) : LinkSys := L.withCrun fun M => Clif.runD L.base L.P F M

theorem mach_std (M : Nat) (g : Clif.Function) : L.std.mach M g = L.mach M g :=
  L.mach_withCrun _ M g

theorem mach_peak (F M : Nat) (g : Clif.Function) : (L.peak F).mach M g = L.mach M g :=
  L.mach_withCrun _ M g

/-- The premises of the linked program do not read the callee runs. -/
theorem Ok.withCrun {L : LinkSys} (hL : L.Ok) (c : Nat → Clif.State → Clif.Outcome) :
    (L.withCrun c).Ok := by
  cases hL; constructor <;> assumption

/-- **The default callee runs** (whole-program runs of at most `M` steps, `Clif.runLoop_linkN`). -/
theorem crunOk_std (hL : L.Ok) : L.std.CrunOk where
  runs M := Clif.runsOf_runLoop L.base L.P M
  zero _ _ _ h := by simp [std, withCrun] at h
  link M hM _ hf s hI hIf hsy _ hEn hEs hEb hEp hst hof :=
    Clif.runLoop_linkN (base := L.base) (syms := L.syms) (M - 1) hL.names hf hL.free
      (hL.indScope _ hf) hEn hEs hEb hEp M s (by omega) hI hIf hsy hst hof

/-- **The callee runs of fuel `F` and bounded depth** (`Clif.runD`, `Clif.runLoop_linkD`): a
complete callee run at depth `M` has at most `M - 1` callers of its own, so its callees run at
depth `M - 1`. -/
theorem crunOk_peak (hL : L.Ok) (F : Nat) : (L.peak F).CrunOk where
  runs M := Clif.runsOf_runD L.base L.P F M
  zero _ _ _ h := by simp [peak, withCrun, Clif.runD] at h
  link M _ _ hf s hI hIf hsy _ hEn hEs hEb hEp hst hof := by
    have hd : 0 < M ∧ Clif.DepthLe L.base L.P (M - 1) s := by
      refine Classical.byContradiction fun hc => hof ?_
      show Clif.runD L.base L.P F M s = _
      simp only [Clif.runD, hc, ↓reduceIte]
    have he : Clif.runD L.base L.P F M s = Clif.runLoop L.base L.P F s := by
      simp only [Clif.runD, hd, and_self, ↓reduceIte]
    obtain ⟨m, hm⟩ := Clif.runLoop_linkD (base := L.base) (syms := L.syms) F (M - 1) hL.names hf
      hL.free (hL.indScope _ hf) hEn hEs hEb hEp F s (by omega) hd.2 hI hIf hsy
      (by rw [← he]; exact hst) (by rw [← he]; exact hof)
    exact ⟨m, hm.trans he.symm⟩

end LinkSys

/-! ## The whole-program theorem -/

/-- **The whole-program theorem for any callee runs** (`LinkSys.CrunOk`): for an outcome `o` of
`f`'s activation that, when it returns or traps, is a run of the program without functions under
`envR M f` (the callee runs at depth `M`), the linked machine of depth `M` refines `o`. -/
theorem backend_correct_program_core (L : LinkSys) (hL : L.Ok) [L.CrunOk]
    {κ : Nat → Clif.Function → Nat} (hκ : L.Budget κ) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (M : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val}
    {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (κ M f) (L.A f).af s)
    (hF : L.F = frameWG (κ M f) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + κ M f) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    (htr : TrapsExplicit (Clif.linkEnvR L.P L.base (L.crun M)) L.P.bare cs) {o : Clif.Outcome}
    (hlink : ((∃ vals cm, o = .returned vals cm) ∨ ∃ c, o = .trapped c) →
      ∃ m, Clif.runLoop (L.envR M f) L.P.bare m cs = o) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach M f) s o := by
  have hc := hL.compiled f hf
  have hfr := lowerRFunc_frame hc.alloc
  have hst := hres
  obtain ⟨hB, hK⟩ := spBody_toNat hres
  have hd : frameDrop (L.A f).af = (L.A f).af.frameSize + 16 := by simp [frameDrop, hfr]
  -- the world side
  have hWE : L.WorldEntry κ M f L.F args cs w₀ := by
    refine ⟨hcs, ⟨hrel, rfl, ?_⟩, ?_, ?_, ?_, ?_, hL.imgF, hpl⟩
    · rw [hbe.other .ERR (by simp [Masked]) (by simp) (by simp)]; exact hent.err
    · refine argsAtEntry_body hfr (entryRegs_of_check hc.lowerOk) hbe hargs (fun off v hm k hk hk' => ?_) hres
      rw [hF] at hk'
      rcases hk' with hw | hi
      · exact stackArgsAvoid_frameW_pipeline hc hres hent hargs off v hm k hk hw
      · exact hsav off v hm k hk hi
    · rw [hbe.sp, hB]; omega
    · intro a ha
      rw [hbe.sp] at ha
      refine ⟨by rw [hF]; exact .inl (.inr ha), fun hi => hgfree a hi ?_⟩
      obtain ⟨h1, h2⟩ := ha
      rw [hB] at h1 h2
      exact ⟨by omega, by omega⟩
    · rw [hbe.sp, hB, hd]
      have := hent.spAligned
      have := L.frameSize_mod hL hf
      omega
  -- the machine side
  have hME : L.MachEntry κ M f L.F L.Img ra s w₀ :=
    ⟨hent.toCall, hres, hgfree, hF.symm, fun _ h => h, himg,
      hbe.w L.F fun r ⟨_, _, hvb, hi, _, hv⟩ =>
        ((ctlCheck_args (lowerRFunc_ok hc.alloc).2.2 hvb hi).2.2 _ hv).2⟩
  -- the whole-program run is a run of the program without functions
  have hIf : Clif.LInv (L.P.only f) cs := runInv_entry (by simp [Clif.Program.only]) hcs
  cases o with
  | stuck m => trivial
  | outOfFuel => trivial
  | returned vals cm =>
    obtain ⟨m, hm⟩ := hlink (.inl ⟨_, _, rfl⟩)
    obtain ⟨us, outs, wf, hus, hlen, hhold, hmemR, -, hall, -⟩ :=
      L.thm hL hκ M f hf L.F args cs w₀ m vals cm hWE hm
    obtain ⟨n, hret, -⟩ := hall L.Img ra s hME
    exact armRefines_of_actRet hus hlen hhold hmemR hret
  | trapped c =>
    obtain ⟨m, hm⟩ := hlink (.inr ⟨_, rfl⟩)
    have ih : 0 < M → L.Thm κ (M - 1) := fun _ => L.thm hL hκ (M - 1)
    have hJ : L.ActInv f (spv w₀) cs := ⟨hIf, hcs.callers, hpl⟩
    have hm' : Clif.runLoop (L.envOf M f (spv w₀)) L.P.bare m cs = .trapped c := by
      rw [L.runLoop_envOf hL hf m cs hJ]; exact hm
    have h := backend_correct_world_pipeline (hL.subset f hf) hc
      (X := L.X κ M f L.F) (syms := L.syms)
      (env := L.envOf M f (spv w₀)) (K := κ M f) (F := L.F) (c := spv w₀) (hL.covered f hf)
      (L.xCallsOk hL hκ ih hf hL.imgF hWE.room hWE.dead hWE.align)
      (L.xCallsIndOk hL hκ ih hf hL.imgF hWE.room hWE.dead hWE.align)
      (fun n b hn => hL.symOk n b hn) rfl hWE.clif hWE.rel hWE.args
      (L.trapsExplicit_envOf hL hf hJ htr) m
    exact h.2 c hm' (L.hooks M) L.Img (L.A f).base ra s ⟨hME.abi, hME.stack, hME.gfree, hME.hF,
      L.calleeOk hL hκ ih hf hME,
      fun _ => L.calleeTryOk hL hκ ih hf hME,
      fun ht => L.tlsOk_hooks (hL.baseTls f hf (hasTls_of_vcode_pipeline hc ht) L.F (κ M f)), hME.body⟩

/-- **`backend_correct_program` with a per-function stack budget** `κ` (`LinkSys.Budget`): the
stack premises and the world's exterior `L.F` use `κ M f` (the callees' stack of the entry
activation) instead of `L.K M`. `backend_correct_program` is the budget `fun M _ => L.K M`; a
program without recursion has a depth-independent one (`FV/E2E/StackBound.lean`). The program
callees run at most `M` steps (`LinkSys.std`, `Clif.runLoop_linkN`). -/
theorem backend_correct_program_budget (L : LinkSys) (hL : L.Ok)
    {κ : Nat → Clif.Function → Nat} (hκ : L.Budget κ) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (M : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val}
    {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (κ M f) (L.A f).af s)
    (hF : L.F = frameWG (κ M f) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + κ M f) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    (htr : TrapsExplicit (Clif.linkEnvN L.P L.base M) L.P.bare cs) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach M f) s (Clif.runLoop L.base L.P (M + 1) cs) := by
  haveI := L.crunOk_std hL
  rw [← L.mach_std]
  have hIf : Clif.LInv (L.P.only f) cs := runInv_entry (by simp [Clif.Program.only]) hcs
  refine backend_correct_program_core L.std (hL.withCrun _) hκ hf M hent hres hF hgfree himg hbe
    hargs hcs hsav hrel hpl htr fun ho => ?_
  exact Clif.runLoop_linkN (base := L.base) (syms := L.syms) M hL.names hf hL.free
    (hL.indScope f hf) (E := L.std.envR M f)
    rfl rfl (fun _ hn => L.std.envR_of (.inl hn))
    (L.std.envR_link hL.names) (M + 1) cs (Nat.le_refl _) (runInv_entry hf hcs) hIf
    (fun _ => hrel.1.symbols)
    (by rcases ho with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> rw [ho] <;> exact fun _ h => nomatch h)
    (by rcases ho with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> rw [ho] <;> exact fun h => nomatch h)

/-- **The whole-program theorem for the run's peak call depth** (L1d): `backend_correct_program_budget`
with the linked machine of depth `d`, the peak call depth of the whole-program CLIF run of at most
`F + 1` steps (`Clif.DepthLe`: every state it reaches has at most `d` callers) instead of its fuel:
the stack premises use `κ d f`, and the program callees run with fuel `F` and at most `d - 1`
callers of their own (`TrapsExplicit` under `Clif.linkEnvD`; `LinkSys.peak`,
`Clif.runLoop_linkD`). -/
theorem backend_correct_program_peak (L : LinkSys) (hL : L.Ok)
    {κ : Nat → Clif.Function → Nat} (hκ : L.Budget κ) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (F d : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState}
    {args : List Clif.Val} {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (κ d f) (L.A f).af s)
    (hF : L.F = frameWG (κ d f) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + κ d f) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    (hd : Clif.DepthLe L.base L.P d cs)
    (htr : TrapsExplicit (Clif.linkEnvD L.P L.base F d) L.P.bare cs) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach d f) s (Clif.runLoop L.base L.P (F + 1) cs) := by
  haveI := L.crunOk_peak hL F
  rw [← L.mach_peak F]
  have hIf : Clif.LInv (L.P.only f) cs := runInv_entry (by simp [Clif.Program.only]) hcs
  refine backend_correct_program_core (L.peak F) (hL.withCrun _) hκ hf d hent hres hF hgfree himg
    hbe hargs hcs hsav hrel hpl htr fun ho => ?_
  exact Clif.runLoop_linkD (base := L.base) (syms := L.syms) F d hL.names hf hL.free
    (hL.indScope f hf) (E := (L.peak F).envR d f)
    rfl rfl (fun _ hn => (L.peak F).envR_of (.inl hn))
    ((L.peak F).envR_link hL.names) (F + 1) cs (Nat.le_refl _) hd (runInv_entry hf hcs) hIf
    (fun _ => hrel.1.symbols)
    (by rcases ho with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> rw [ho] <;> exact fun _ h => nomatch h)
    (by rcases ho with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> rw [ho] <;> exact fun h => nomatch h)

/-- **The backend's end-to-end theorem for a linked program** (`docs/contracts/e2e.md`,
"Linking at the Arm level"): for a function `f` of a program `P` whose functions are compiled
and laid out as `L` describes (`L.Ok`), the Arm machine whose calls of the program's functions
run their compiled code (`L.mach M f`: the linked hooks of depth `M`, `LinkSys.hooks`) refines
the **whole-program** CLIF run of at most `M + 1` steps, from an ABI entry state with the code
image loaded and stack for `M` call levels. The addresses outside the world `L.F` are the entry
activation's frame, its callees' stack and the code (`hF`). The program callees' contracts are
discharged (by induction on the depth, `LinkSys.thm`); the premises left are the base
environment's contracts, the scope and the link layout (`LinkSys.Ok`), and the entry. The run
premise `TrapsExplicit` is about the run of `f`'s activation in the program without functions
(`P.bare`: every program callee, `f` included, an atomic whole-program run): it has no
indirect-call clause left. When a program callee has stack slots (`NeedSlots`), the CLIF entry
memory's slot-placement oracle (`Clif.Mem.place`) has the body's `sp` and the program's compiled
frames (`hpl`): CLIF leaves stack-slot addresses unspecified, and this picks the run that places
them where the compiled code does. -/
theorem backend_correct_program (L : LinkSys) (hL : L.Ok) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (M : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val}
    {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (L.K M) (L.A f).af s)
    (hF : L.F = frameWG (L.K M) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + L.K M) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    (htr : TrapsExplicit (Clif.linkEnvN L.P L.base M) L.P.bare cs) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach M f) s (Clif.runLoop L.base L.P (M + 1) cs) :=
  backend_correct_program_budget L hL (κ := fun M _ => L.K M) (L.budget_K hL) hf M hent hres hF
    hgfree himg hbe hargs hcs hsav hrel hpl htr

/-- **The returning runs**: `backend_correct_program_budget` without the run premise `TrapsExplicit`
(a returning run satisfies it, `trapsExplicit_of_returned`). -/
theorem backend_correct_program_returned_budget (L : LinkSys) (hL : L.Ok)
    {κ : Nat → Clif.Function → Nat} (hκ : L.Budget κ) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (M : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val}
    {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (κ M f) (L.A f).af s)
    (hF : L.F = frameWG (κ M f) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + κ M f) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    {vals : List Clif.Val} {cm : Clif.Mem}
    (hrun : Clif.runLoop L.base L.P (M + 1) cs = .returned vals cm) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach M f) s (.returned vals cm) := by
  have hIf : Clif.LInv (L.P.only f) cs := runInv_entry (by simp [Clif.Program.only]) hcs
  obtain ⟨m, hm⟩ := Clif.runLoop_linkN (base := L.base) (syms := L.syms) M hL.names hf hL.free
    (hL.indScope f hf)
    (E := Clif.linkEnvN L.P L.base M) rfl rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    (M + 1) cs (Nat.le_refl _) (runInv_entry hf hcs) hIf
    (fun _ => hrel.1.symbols) (by rw [hrun]; exact fun _ h => nomatch h)
    (by rw [hrun]; exact fun h => nomatch h)
  rw [hrun] at hm
  rw [← hrun]
  exact backend_correct_program_budget L hL hκ hf M hent hres hF hgfree himg hbe hargs hcs hsav hrel hpl
    (trapsExplicit_of_returned hm)

/-- **The returning runs**: `backend_correct_program` without the run premise `TrapsExplicit`
(a returning run satisfies it, `trapsExplicit_of_returned`). -/
theorem backend_correct_program_returned (L : LinkSys) (hL : L.Ok) {f : Clif.Function}
    (hf : f ∈ L.P.funcs) (M : Nat) {ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val}
    {cs : Clif.State}
    (hent : AbiEntry (L.A f).fb (L.A f).base ra s) (hres : StackAvail (L.K M) (L.A f).af s)
    (hF : L.F = frameWG (L.K M) (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase
      (RAFrame.compute (L.A f).vcp (L.A f).rf).size (L.A f).af L.Img s)
    (hgfree : ∀ a, L.Img a → ¬ StackBelow (frameDrop (L.A f).af + L.K M) (spv s) a)
    (himg : ∀ a, L.Img a → s.mem a = L.imgMem a)
    (hbe : BodyEntry (L.A f).af s w₀) (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hsav : StackArgsAvoid L.Img f.sig args s)
    (hrel : Rel.holds ⟨L.F, L.syms, (L.A f).af.slotBase,
      (RAFrame.compute (L.A f).vcp (L.A f).rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (hpl : L.NeedSlots → L.PlaceAt cs.mem (spv w₀))
    {vals : List Clif.Val} {cm : Clif.Mem}
    (hrun : Clif.runLoop L.base L.P (M + 1) cs = .returned vals cm) :
    ArmRefines (L.A f).fb (L.A f).base ra (L.mach M f) s (.returned vals cm) :=
  backend_correct_program_returned_budget L hL (κ := fun M _ => L.K M) (L.budget_K hL) hf M hent
    hres hF hgfree himg hbe hargs hcs hsav hrel hpl hrun

end E2E
