import FV.Opt.Proof.RuleSkelEmbed

namespace Opt.Proof

open Isle Isle.Opt Isle.Interp Clif

@[opt_monad] theorem divc_dcm_data (ty : TypeId) (fs : List V) : dcm ty fs = .data ty 0 fs := rfl

theorem divc_false_beq_true : ((false == true) = true) = False := by decide
theorem divc_true_beq_true : ((true == true) = true) = True := by decide

syntax "divc_den" : tactic
syntax "divc_node" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| divc_den) => `(tactic| first
      | (apply Valuation.le_trans hle1 hle3; assumption)
      | (apply GraphOk.make_val hG (by opt_P); rfl)
      | (apply GraphOk.make_val hG (by opt_P); divc_node)
      | (apply GraphOk.make_le hG (by opt_P); divc_den))

set_option hygiene false in
macro_rules
  | `(tactic| divc_node) => `(tactic| (
      simp only [evalNode_binary_iff, evalNode_unary, evalNode_icmp, evalNode_iconst,
        evalNode_select, evalNode_bitselect, evalNode_bmask, evalNode_uextend, evalNode_sextend,
        evalNode_ireduce,
        Clif.BinaryOp.isShift, Bool.false_eq_true, ite_false, ite_true, Clif.Frame.regs]
      repeat (first | (apply Exists.intro) | (apply And.intro) | divc_den)
      all_goals (try rfl)))

end Opt.Proof
