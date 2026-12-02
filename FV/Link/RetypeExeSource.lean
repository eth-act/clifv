import FV.Link.RetypeInput
import FV.Link.SemanticExeSourceTCp

set_option autoImplicit false
namespace Link.SemanticCompilerWith

open E2E E2E.LinkCheck E2E.BinCheck E2E.Elf E2E.SemanticBinary E2E.SemanticExecBytes
  Backend Opt.Legalize128 Opt.Retype

/-- The typed Stock attempt on the retyped compilation copy refines the original bundle.
The scalar legalizer's memory premises apply to the intermediate source run. -/
theorem attemptT_correct_sourceVec128 {lower : ProductionLowering} {O G S : LinkSpec}
    {file0 file : ByteArray} (h : attemptT lower S file0 = .ok file)
    (hv : O.retypeVec128 = .ok G) (hcp : S.funcs = G.input0.funcs.map FnInput.cp)
    (hsrc : SrcScopeB G.input0 = true)
    (B : BaseEnv) (hB : BaseOk (sys (input lower S true) B))
    (hH : HooksSim (input lower S true) B) (hkeep : Opt.EnvKeepsSymbols B.env)
    (hlegal : (∃ f ∈ G.input0.srcProg.funcs, mentions128 f = true) →
      Opt.Legal.HelperOk B.env ∧ Opt.Legal.ExtLegal B.env ∧ Opt.Legal.EnvKeepsBounded B.env)
    (hsig : (∃ g ∈ (prog (input lower S true)).funcs, ¬ Clif.IndFree g) →
      ∀ n, B.env.sigOf n = none)
    {n : String} {f f' : Clif.Function} (hf : O.input0.srcProg.func? n = some f)
    (hf' : (prog (input lower S true)).func? n = some f')
    (hc : ¬ SemanticStackBound.CycleFrom
      (SemanticStackBound.Calls (input lower S true) (input lower S true).results) f')
    {r : Arm.ArmState} {args args' : List Clif.Val} {cs cs' : Clif.State}
    (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S true) (BinCheck.roByte (input lower S true) S.data) f'
      (SemanticStackBound.stackFn (input lower S true) f') r args' cs'.mem)
    (hr : ClifRun (input lower S true) B f' r args' cs')
    (hcs : ClifEntry f args cs)
    (hexp : Opt.Legal.ExpRel ((Opt.Legal.groups f.sig.params).getD []) args args')
    (hsl : cs'.frame.slots = cs.frame.slots) (hmem : cs'.mem = cs.mem)
    (hbnd : ∀ s', Opt.Legal.SReach B.env G.input0.srcProg (prepareVec128Entry f cs) s' →
      Opt.Legal.MemBounded s'.mem) (M : Nat) :
    (∀ vals cm, Clif.runLoop B.env O.input0.srcProg M cs = .returned vals cm →
      ∃ vals', Opt.Legal.ExpRel ((Opt.Legal.groups f.sig.returns).getD []) vals vals' ∧
        ExecBytes.ExecRefinesT (art (input lower S true) f').fb (art (input lower S true) f').base
          (xreg 30 r) (step (input lower S true) B file) r
          (RelocAtWithResults (input lower S true) (input lower S true).results)
          (.returned vals' cm)) ∧
    ((∀ M, TrapsExplicit (Clif.linkEnvN (prog (input lower S true)) B.env M)
        (prog (input lower S true)).bare cs') →
      Opt.Legal.NoMemTrap B.env G.input0.srcProg (prepareVec128Entry f cs) → ∀ c,
      Clif.runLoop B.env O.input0.srcProg M cs = .trapped c →
      ExecBytes.ExecRefinesT (art (input lower S true) f').fb (art (input lower S true) f').base
        (xreg 30 r) (step (input lower S true) B file) r
        (RelocAtWithResults (input lower S true) (input lower S true).results)
        (.trapped c)) := by
  obtain ⟨he, hs, hm, fuel, hrun⟩ := O.retypeVec128_entry_refines hv hkeep hcs M
  have hsig' := (prepareVec128_simX f).sig
  have hcp' := attemptT_correct_sourceCp h hcp hsrc B hB hH hkeep hlegal hsig
    (O.retypeVec128_func hv hf) hf' hc hX ho hr he (by rwa [hsig'])
    (hsl.trans hs.symm) (hmem.trans hm.symm) hbnd fuel
  rw [hsig'] at hcp'
  exact ⟨fun vals cm hret => hcp'.1 vals cm (hrun.1 vals cm hret),
    fun htr hn c ht => hcp'.2 htr hn c (hrun.2 c ht)⟩

end Link.SemanticCompilerWith
