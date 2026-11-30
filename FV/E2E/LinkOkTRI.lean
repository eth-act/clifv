import FV.E2E.LinkArmTR
import FV.E2E.LinkOwnFramesDefs
import FV.E2E.ClifEnvOnly

/-!
# The typed link premises over the externs a function invokes (#1086, #1124, #1152)

`LinkSys.OkTR` (`LinkArmTR`) states two conditions over every *declared* program extern while the
world theorems need them only for the externs an activation invokes:

* `OkTR.outFits`: the stack-passed arguments of every function of `P` that `g` declares fit `g`'s
  outgoing-argument area. blake3's `test_hash_many#1` declares the 10-parameter `hash_many` only
  to take its address (`func_addr`): its outgoing area is empty (Cranelift sizes it over the call
  sites) and the field is false (#1086).
* `OkTR.indSig`: every function an indirect call of `g` may enter takes register arguments.
  blake3's `test_hash_many_fn` enters `hash_many` through a pointer (#1086).

`LinkSys.OkTRI` (new name; `OkTR` is unchanged) is `OkTR` with
* `outFits` for the externs `g` calls directly (`CallsN`: a `call` or `try_call` of a declaration
  with that name, `LinkCheck.calledRefs`), or for every declared one when `g` has an indirect call
  (a conservative rule: an indirect call may name any declared function);
* `indSig` also admitting a callee with stack-passed parameters when each indirect call of `g`
  with its parameter types puts them where it expects them (equal `locsOf`);
* `indOutFits`: the stack-passed arguments of `g`'s indirect calls fit its outgoing area.

The world theorems are applied (`LinkArmTRI.thm_ofTRI`) at the environment that answers only
the invocations of `g`'s calls (`Clif.Env.only`, `InvokedA`): the run is the same there
(`Clif.step_only`, every state of the activation is in `g`'s blocks) and the callee contract of
an extern `g` never invokes is vacuous (`xCallsOk_only`). This module has the generic lemmas and
the structure.
-/

namespace E2E
open Backend Backend.Proof Backend.Proof.Driver E2E.LinkCheck

set_option autoImplicit false

/-- **`g` calls a declaration named `n` directly**: a `call` or `try_call` of a `FnRef` of `g`
(`LinkCheck.calledRefs`) whose declaration has the name `n`. -/
def CallsN (g : Clif.Function) (n : String) : Prop :=
  ∃ fn ∈ calledRefs g, ∃ e, g.extern? fn = some e ∧ e.name = n

/-- The invocations an activation of `g` answers (`Clif.Env.only`): the names `g` calls
directly, every name when `g` has an indirect call. -/
def InvokedA (g : Clif.Function) : String → List Clif.Val → Clif.Mem → Prop :=
  fun n _ _ => CallsN g n ∨ ¬ Clif.IndFree g

/-- **A step of a frame of `g` invokes only what `InvokedA g` answers.** -/
theorem invokedA_of_frame {P : Clif.Program} {g : Clif.Function} (hfree : Clif.LinkFree g)
    {env : Clif.Env} {p : Clif.Program} {s : Clif.State} (hF : Clif.LFrame (P.only g) s.frame)
    {n : String} {vals : List Clif.Val} {m : Clif.Mem} (h : Clif.Invoked env p s n vals m) :
    InvokedA g n vals m := by
  obtain ⟨hf, hpos⟩ := hF
  have hfg : s.frame.func = g := by simpa [Clif.Program.only] using hf
  obtain ⟨-, hI⟩ := h
  rcases hpos with ⟨b, hb, hsuf, ht⟩ | ⟨hnil, bc, ht⟩
  · rw [hfg] at hb
    split at hI
    · rename_i st rest hbd
      have hst : st ∈ b.body := hsuf.subset (by rw [hbd]; exact List.mem_cons_self ..)
      split at hI
      · rename_i fn args hi
        obtain ⟨e, he, hen, -⟩ := hI
        refine .inl ⟨fn, ?_, e, by rw [← hfg]; exact he, hen⟩
        simp only [calledRefs, List.mem_flatMap, List.mem_append, List.mem_filterMap]
        exact ⟨b, hb, .inl ⟨st, hst, by rw [hi]⟩⟩
      · rename_i sig callee args hi
        exact .inr fun hif => (hif b hb).1 st hst sig callee args hi
      · exact hI.elim
    · rename_i hbd
      split at hI
      · rename_i fn args et htm
        obtain ⟨e, he, hen, -⟩ := hI
        refine .inl ⟨fn, ?_, e, by rw [← hfg]; exact he, hen⟩
        simp only [calledRefs, List.mem_flatMap, List.mem_append]
        exact ⟨b, hb, .inr (by rw [← ht, htm]; exact List.mem_singleton_self _)⟩
      · rename_i fn args htm
        exact absurd (ht.symm.trans htm) (hfree b hb fn args)
      · rename_i callee args et htm
        exact .inr fun hif => (hif b hb).2 callee args et (ht.symm.trans htm)
      · exact hI.elim
  · split at hI
    · rename_i st rest hbd
      rw [hnil] at hbd; cases hbd
    · split at hI
      · rename_i fn args et htm
        rw [ht] at htm; cases htm
      · rename_i fn args htm
        rw [ht] at htm; cases htm
      · rename_i callee args et htm
        rw [ht] at htm; cases htm
      · exact hI.elim

theorem onlyFn_returned {A : String → List Clif.Val → Clif.Mem → Prop} {n : String}
    {g : List Clif.Val → Clif.Mem → Clif.Outcome} {vals : List Clif.Val} {m : Clif.Mem}
    {rv : List Clif.Val} {m' : Clif.Mem}
    (h : Clif.onlyFn A n g vals m = Clif.Outcome.returned rv m') :
    A n vals m ∧ g vals m = Clif.Outcome.returned rv m' := by
  by_cases hA : A n vals m
  · rw [Clif.onlyFn_of hA] at h
    exact ⟨hA, h⟩
  · rw [Clif.onlyFn_of_not hA] at h
    cases h

/-- **The callee contract at `env.only A`**: only the externs `A` answers need `env`'s. -/
theorem xCallsOk_only {env : Clif.Env} {A : String → List Clif.Val → Clif.Mem → Prop}
    {exts : List Clif.ExtFunc} {MR : MemRelT} {X : ExtSem}
    (h : ∀ ext ∈ exts, (∃ vals m, A ext.name vals m) → XCallsOk env [ext] MR X) :
    XCallsOk (env.only A) exts MR X := by
  intro ext hin g sl cm w d uses args vals rvals cm' hg hd hargs hmr hret hrl
  obtain ⟨g0, hg0, rfl⟩ := Clif.Env.only_extern_eq hg
  obtain ⟨hA, hret0⟩ := onlyFn_returned hret
  exact h ext hin ⟨vals, cm, hA⟩ ext (List.mem_singleton_self _) g0 sl cm w d uses args vals
    rvals cm' hg0 hd hargs hmr hret0 hrl

theorem xCallsIndOk_only {env : Clif.Env} {A : String → List Clif.Val → Clif.Mem → Prop}
    {sigs : List Clif.Signature} {MR : MemRelT} {X : ExtSem} (h : XCallsIndOk env sigs MR X) :
    XCallsIndOk (env.only A) sigs MR X := by
  intro sig hsig n g sl cm w u args vals rvals cm' hg hsg hu hargs hmr hret hrl hty
  obtain ⟨g0, hg0, rfl⟩ := Clif.Env.only_extern_eq hg
  exact h sig hsig n g0 sl cm w u args vals rvals cm' hg0 hsg hu hargs hmr
    (onlyFn_returned hret).2 hrl hty

theorem regCompatInd_only {P : BitVec 64 → Clif.Signature → Prop} {env : Clif.Env}
    {A : String → List Clif.Val → Clif.Mem → Prop} {sigs : List Clif.Signature}
    {syms : String → Option Nat} (h : RegCompatInd P env sigs syms) :
    RegCompatInd P (env.only A) sigs syms := by
  intro sig hsig n g hg hsg b hb s hP
  obtain ⟨g0, hg0, -⟩ := Clif.Env.only_extern_eq hg
  exact h sig hsig n g0 hg0 hsg b hb s hP

theorem callLg_only {env : Clif.Env} {A : String → List Clif.Val → Clif.Mem → Prop}
    {exts : List Clif.ExtFunc} {sigs : List Clif.Signature} {n : String} {sig : Clif.Signature}
    {vals : List Clif.Val} {cm : Clif.Mem} (h : CallLg (env.only A) exts sigs n sig vals cm) :
    CallLg env exts sigs n sig vals cm := by
  obtain ⟨hk, g, rv, cm', hg, hr⟩ := h
  obtain ⟨g0, hg0, rfl⟩ := Clif.Env.only_extern_eq hg
  exact ⟨hk, g0, rv, cm', hg0, (onlyFn_returned hr).2⟩

theorem xni_mono {F : BitVec 64 → Prop} {syms : String → Option Nat} {exts : List Clif.ExtFunc}
    {sigs : List Clif.Signature} {c : BitVec 64}
    {Lg Lg' : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop} {X : ExtSem}
    (hLg : ∀ n sig vals cm, Lg' n sig vals cm → Lg n sig vals cm)
    (h : XNI F syms exts sigs c Lg X) : XNI F syms exts sigs c Lg' X := by
  intro n sig vals cm args d uses Z w w' o x o' x' hlg
  exact h n sig vals cm args d uses Z w w' o x o' x' (hLg _ _ _ _ hlg)

/-- Signatures `abiMatch` relates have the same argument locations. -/
theorem locsOf_of_abiMatch {d t : Clif.Signature} (h : d.abiMatch t = true) :
    locsOf d = locsOf t := by
  obtain ⟨h1, h2, -⟩ := Clif.Signature.abiMatch_eq_true.mp h
  have hd : sigArgLocs d = sigArgLocs t := by
    rw [← sigArgLocs_stripExt d, ← sigArgLocs_stripExt t, map_stripExt_eq h1 h2]
  unfold locsOf
  rw [hd]

/-- **A call's argument placement depends on the signature's locations only.** -/
theorem argsAt_of_locs {s t : Clif.Signature} (hl : locsOf s = locsOf t) {vals : List Clif.Val}
    {args : List CV} {w : Arm.ArmState} (hlen : vals.length = t.params.length)
    (h : ArgsAt s vals args w) : ArgsAt t vals args w := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hlen, ?_, ?_⟩
  · unfold regArgVals at h2 ⊢
    rw [← hl]
    exact h2
  · unfold StackArgsAt at h3 ⊢
    rw [← hl]
    exact h3

namespace LinkSys
variable (L : LinkSys)

/-- **The premises of the typed linked program with the register-guarded calls, over the
externs an activation invokes** (#1086): `OkTR` with `outFits` for the externs `g` calls directly
(every declared one when `g` has an indirect call), `indSig` admitting stack-passed parameters at
the locations of `g`'s indirect calls, and `indOutFits`. `OkTR`'s doc: `OkT` with the artifact
contract `CompiledAnyTSR` and, at a `blr` site, its shape (`blrShape`) in place of the registers of
every function it may enter (`OkT.blrRegs`), and the return classes (`retCls`). -/
structure OkTRI : Prop where
  /-- distinct names, no `return_call` -/
  names : (L.P.funcs.map (·.name)).Nodup
  free : ∀ g ∈ L.P.funcs, Clif.LinkFree g
  /-- S11f (#35): the scope with the proven float operations (it was `InSubsetTC`,
  `InSubsetTC.toTCF`) -/
  subset : ∀ g ∈ L.P.funcs, InSubsetTCF L.P.bare g
  /-- #722: either typed artifact, or the Stock artifact of an integer function without `sret`
  parameter (`CompiledAnyTS`; it was `CompiledAnyT`, its left case) -/
  compiled : ∀ g ∈ L.P.funcs, CompiledAnyTSR L.P.bare g (L.A g).k (L.A g).vc (L.A g).vcp
    (L.A g).rf (L.A g).af (L.A g).fa (L.A g).fb
  /-- an `sret` function is in subset E, with the integer artifact contract, or (#722) its
  artifact's returns are in their `retX` registers (`RetsX`: the integer results in x0.., the
  struct pointer in x8 (#587), for any typed artifact) -/
  sretE : ∀ g ∈ L.P.funcs, g.sig.params.any (·.purpose == .sret) = true →
    (InSubset L.P.bare g ∧ CompiledEither g (L.A g).k (L.A g).vc (L.A g).vcp (L.A g).rf
      (L.A g).af (L.A g).fa (L.A g).fb) ∨ RetsX g.sig.returns.length (L.A g).vc
  covered : ∀ g ∈ L.P.funcs, FormsCovered ⟨(L.A g).fa.k, (L.A g).af.slotBase⟩ (L.A g).vcp
  /-- scope: the outgoing-argument area of a function holds the stack-passed arguments of the
  functions of `P` it calls directly (`CallsN`: a `call` or `try_call` of a declaration with that
  name), or, when it has an indirect call, of every function of `P` it declares (#1086; `OkTR`
  asks it for every declaration; checked per declaration; vacuous for register-only signatures) -/
  outFits : ∀ g ∈ L.P.funcs, ∀ e ∈ g.externs.map (·.2), (L.P.func? e.name).isSome →
    (CallsN g e.name ∨ ¬ Clif.IndFree g) →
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
  /-- scope: a call of a function `h` of `P` passes its arguments (of either class) in `h`'s
  parameter registers and takes its results from `h`'s return registers by class (`sigRetRegs`:
  those of its defs that are results; the defs past them are a `try_call`'s exception payload
  registers; checked per call site; #742: it had integer vregs and x0..) -/
  callRegs : ∀ g ∈ L.P.funcs, ∀ info h, L.ProgSite g info h →
    ∃ n Lc Dc, info = ⟨.sym n, argPairsC Lc, callDefsC Dc⟩ ∧ Lc.map (·.2.2) = regLocs h.sig ∧
      (Dc.map (·.1)).take (sigRets h.sig).length = (sigRetRegs h.sig).take Dc.length
  /-- a `blr` call site (an indirect call, or a call through the GOT) calls through an integer
  vreg and passes and receives on vregs (checked per site; its registers are the entered function's
  by the register guard of the world theorems, `RegGuard`, not by a per-target check: #753) -/
  blrShape : ∀ g ∈ L.P.funcs, ∀ info, (L.A g).vcp.CallSite info → (∀ n, info.dest ≠ .sym n) →
    ∃ t Lc Dc, info = ⟨.reg (.vreg t .int), argPairsC Lc, callDefsC Dc⟩
  /-- every declared return of a function of `P` and of its indirect-call signatures has its
  type's register class (`retClass`; checked per function) -/
  retCls : ∀ g ∈ L.P.funcs, (∀ p ∈ g.sig.returns, retClass p = tyClass p.ty) ∧
    ∀ s ∈ indSigs g, ∀ p ∈ s.returns, retClass p = tyClass p.ty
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
  take their arguments in registers (an `sret` pointer in x8), or (#1086, stack-passed
  parameters) where each indirect call of `g` with their parameter types puts them (`locsOf`;
  `OkTR` asks for registers only) -/
  indSig : ∀ g ∈ L.P.funcs, ¬ Clif.IndFree g →
    ∀ h ∈ L.P.funcs, L.MayCall g h.name → ((∃ sig ∈ indSigs g, IndSigMatch sig h) ∨
      (DeclN g h.name ∧ ∃ sig ∈ indSigs g, IndTyMatch sig h)) →
      ∃ bytes, sigParamBytes h.sig = .ok bytes ∧ (bytes.length ≤ 8 ∨
        ∀ sig ∈ indSigs g, IndTyMatch sig h → locsOf sig = locsOf h.sig)
  /-- scope (#1086): the outgoing-argument area of a function holds the stack-passed arguments of
  its indirect calls (checked per call-site signature; vacuous for register-only signatures) -/
  indOutFits : ∀ g ∈ L.P.funcs, ∀ sig ∈ indSigs g,
    ∀ (i off : Nat) (p : Clif.AbiParam), (locsOf sig)[i]? = some (ArgLoc.stack off) →
      sig.params[i]? = some p →
      off + p.ty.bytes ≤ (RAFrame.compute (L.A g).vcp (L.A g).rf).intBase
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

end LinkSys
end E2E
