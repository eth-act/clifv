import FV.E2E.GuardedVecMem
import FV.E2E.GuardedQSelect
import FV.E2E.NativeQABI
import FV.Backend.Proof.NativeQContext
import FV.E2E.NativeReceiptSim
import FV.E2E.NativeReceiptEdge

#print axioms Backend.Proof.qMemRootInstB_sound
#print axioms Backend.Proof.qMemRootInst_ok
#print axioms Backend.Proof.qMemAddr_of_amodeAddr
#print axioms Backend.Proof.os_qLoad
#print axioms Backend.Proof.os_qStore
#print axioms E2E.withQMem_refines
#print axioms E2E.qMemRootInst_guarded
#print axioms E2E.os_withQMem_load
#print axioms E2E.os_withQMem_store
#print axioms Backend.Proof.nativeQArgBytes_vec
#print axioms Backend.Proof.argLocStep_q_reg
#print axioms Backend.Proof.argLocStep_q_stack
#print axioms Backend.Proof.qStackAddr_eq
#print axioms Backend.Proof.nativeQStackTransfer
#print axioms Backend.Proof.bitcast_q_q_okT
#print axioms Backend.Proof.nativeQSelect_encoded
#print axioms Backend.Proof.select_q_root_ok
#print axioms E2E.withQSelect_refines
#print axioms E2E.withQSelect_refines_q
#print axioms E2E.os_withQSelect
#print axioms Backend.Proof.nativeQCtxCheck_sound
#print axioms Backend.Proof.qMemTrace_ok
#print axioms Backend.Proof.qMemRun_ok
#print axioms Backend.Proof.nativeQStackLayoutB_sound
#print axioms E2E.qStackArg_call
#print axioms E2E.nativeQArgsIn_blWord
#print axioms E2E.nativeQArgsIn_blr
#print axioms E2E.nativeQArgsIn_body
#print axioms Backend.Proof.retRegsK_pins
#print axioms E2E.nativeQArgsAtEntry_of_body
#print axioms E2E.nativeQEntryLoad_seq
#print axioms E2E.nativeQEntryLoads_run
#print axioms Backend.Proof.nativeQEntryCheck_steps
#print axioms E2E.withQMem_memRefines
#print axioms E2E.withQMem_memRefinesFP
#print axioms E2E.nativeEntrySchedule_steps
#print axioms E2E.qMemRun_steps
#print axioms E2E.qMemFragment_trap
#print axioms E2E.nativeQSem_refines
#print axioms E2E.nativeQSem_driver
#print axioms E2E.nativeSelectDirect_steps
#print axioms E2E.nativeSelectRunB_sound
#print axioms E2E.nativeQStmt_sound
#print axioms E2E.nativeBitcastB_sound
#print axioms E2E.nativeQEntry_steps
#print axioms E2E.nativeEntryStack_held
#print axioms E2E.nativeEntryStack_preserves_pin
#print axioms E2E.nativeEntryReg_held
#print axioms E2E.nativeEntryParams_held
#print axioms E2E.nativeQEntry_held_steps
#print axioms E2E.nativeQStmt_steps
#print axioms E2E.nativeQFragment_rename_steps
#print axioms E2E.nativeResultFrame_held
#print axioms E2E.qMemFragmentB_mapRegs
#print axioms E2E.NativeCheckedBody.stmt_source_step
#print axioms E2E.NativeCheckedBody.block_return
#print axioms E2E.NativeCheckedBody.entry_return
#print axioms E2E.NativeCheckedBody.source_block_return
#print axioms E2E.nativeJump_step
#print axioms E2E.nativeEdge_enterHeld
#print axioms E2E.nativeJump_enter
#print axioms E2E.nativeSplitEdge_sound
#print axioms E2E.nativeBrif_split_step
#print axioms E2E.nativeBrif_notZero
#print axioms E2E.nativeBrifTestB_sound
#print axioms E2E.nativeBrif_checked_split
#print axioms E2E.nativeDirectArm_sound
#print axioms E2E.nativeBrif_checked_direct
#print axioms E2E.NativeCheckedBody.source_prefix
#print axioms E2E.NativeCheckedBody.source_block_jump
#print axioms E2E.NativeCheckedBody.source_block_brif
