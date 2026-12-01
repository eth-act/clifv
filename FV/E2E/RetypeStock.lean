import FV.E2E.RetypeLegal
import FV.E2E.SemanticReturnPinsPass

namespace E2E
open Backend Backend.Proof Backend.Proof.Driver Backend.Stock.Proof Opt.Retype
set_option autoImplicit false

/-- The Stock return-pin artifact, after checked vector retyping, i128 legalization and a
shape-preserving pass, refines returns of the original source function. -/
theorem backend_correct_retype_legal_pass_wide_semantic_return_pins
    {T : Clif.Function → Clif.Function} {f g : Clif.Function} {cert : Opt.Legalize128.Cert}
    (hok : okB vec128 f = true) (hchk : Opt.Legal.checkW (retype vec128 f) g cert = true)
    (hT : ∀ f, Opt.FunSimX f (T f)) (hS : ∀ f, ShapeFacts f (T f))
    {p p' : Clif.Program} {k : Nat} {vc vcp : VCode}
    {rf : RFunc} {af : AFunc} {fa : FnAsm} {fb : FnBin} {mode : ReturnPinMode}
    (hsub : InSubset p' g) (hc : CompiledSemanticReturnPins (T g) k vc vcp rf af fa fb mode)
    {X : ExtSem} {syms : String → Option Nat} {slotOff K : Nat}
    {F : BitVec 64 → Prop} {c : BitVec 64}
    (hext : ∀ fn e, (retype vec128 f).extern? fn = some e → p.func? e.name = none)
    (hext' : ∀ fn e, g.extern? fn = some e → p'.func? e.name = none)
    (hind : (∃ sig, Opt.Legal.IndSite (retype vec128 f) sig) →
      p'.funcs.map (·.name) = p.funcs.map (·.name) ∧ p.externNames <+: p'.externNames)
    (hcov : FormsCovered ⟨fa.k, af.slotBase⟩ vcp)
    (hX : XCallsOk Clif.Rust.env (g.externs.map (·.2))
      (RelW ⟨F, syms, slotOff, (RAFrame.compute vcp rf).intBase⟩ g c) X)
    (hXI : XCallsIndOk Clif.Rust.env (indSigs (T g))
      (RelW ⟨F, syms, slotOff, (RAFrame.compute vcp rf).intBase⟩ g c) X)
    (hsym : ∀ n b, syms n = some b → X.sym n 0 = BitVec.ofNat 64 b)
    (hslot : af.slotBase = slotOff)
    {w₀ : Arm.ArmState} {args args' : List Clif.Val} {cs cs' : Clif.State}
    (hexp : Opt.Legal.ExpRel ((Opt.Legal.groups f.sig.params).getD []) args args')
    (hcs : ClifEntry f args cs) (hcs' : ClifEntry g args' cs')
    (hsl : cs'.frame.slots = cs.frame.slots) (hmem : cs'.mem = cs.mem)
    (hrel : RelW ⟨F, syms, slotOff, (RAFrame.compute vcp rf).intBase⟩ g c cs'.frame.slots cs'.mem w₀)
    (hargs : ArgsAtEntry F g.sig args' w₀)
    (htrS : TrapsExplicit Clif.Rust.env p (retypeEntry vec128 f cs))
    (htr : TrapsExplicit Clif.Rust.env (passProg T p') (passEntry T g cs')) (fuel : Nat) :
    ∀ vals cm, Clif.runLoop Clif.Rust.env p fuel cs = .returned vals cm →
      ∃ vals', Opt.Legal.ExpRel ((Opt.Legal.groups f.sig.returns).getD []) vals vals' ∧
      ∃ (us : List (Reg × Reg)) (outs : List CV) (w : Arm.ArmState),
        ReturnPinMode.Valid mode g vals' us ∧ us.length = outs.length ∧
        PrefixHold vals' outs ∧ MemRel F syms cm w ∧ vc.RetsSite us ∧
        (∀ (H : ArmHooks) (G : BitVec 64 → Prop) (base ra : BitVec 64) (s : Arm.ArmState),
          ActEntry vcp rf af fa fb K F G X H base ra s w₀ →
          ∃ n, ActRet ra F G us outs w s (runX (ArmStepX X H fa) n s) ∧
            PostTrace fa af base (ArmStepX X H fa) s n ∧
            ∀ i < n, actGoodX vcp rf af fa fb base s X H K G (GotV vcp)
              (runX (ArmStepX X H fa) i s)) ∧
        (XNI F syms (g.externs.map (·.2)) (indSigs (T g)) c
          (CallLg Clif.Rust.env (g.externs.map (·.2)) (indSigs (T g))) X → XTls F X →
        ∀ (D : BitVec 64 → Prop) (w₀' : Arm.ArmState),
          RelW ⟨F, syms, slotOff, (RAFrame.compute vcp rf).intBase⟩ g c cs'.frame.slots cs'.mem w₀' →
          SameWorld (fun b => F b ∨ D b) w₀ w₀' →
          (∀ r v, (ArgLoc.reg r, v) ∈ (locsOf g.sig).zip args' → regVal w₀' r = regVal w₀ r) →
          (∀ off v, (ArgLoc.stack off, v) ∈ (locsOf g.sig).zip args' → ∀ k < v.ty.bytes,
            w₀'.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k) =
              w₀.mem (Arm.r (.GPR 29#5) w₀ + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k)) →
          ∀ (H : ArmHooks) (G : BitVec 64 → Prop) (base ra : BitVec 64) (s : Arm.ArmState),
            ActEntry vcp rf af fa fb K F G X H base ra s w₀' →
            ∃ n, ActRet ra (fun a => F a ∨ D a) G us outs w s (runX (ArmStepX X H fa) n s) ∧
              PostTrace fa af base (ArmStepX X H fa) s n ∧
              ∀ i < n, actGoodX vcp rf af fa fb base s X H K G (GotV vcp)
                (runX (ArmStepX X H fa) i s)) := by
  obtain ⟨he, -, hs, hm⟩ := clifEntry_retype hok hcs
  obtain ⟨n, hn⟩ := retype_entry_refines hok RustSyms.envKeepsSymbols_env p hcs fuel
  intro vals cm hret
  exact backend_correct_legal_pass_wide_semantic_return_pins hchk hT hS hsub hc hext hext' hind
    hcov hX hXI hsym hslot hexp he hcs' (hsl.trans hs.symm) (hmem.trans hm.symm)
    hrel hargs htrS htr n vals cm (hn.1 vals cm hret)

end E2E
