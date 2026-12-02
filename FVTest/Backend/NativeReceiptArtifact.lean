import FV.Clif.Parse
import FV.E2E.NativeReceiptArtifact
import FV.Backend.Proof.EncodeStep

open Backend E2E

private def runUntil (pc : BitVec 64) : Nat → Arm.ArmState → Arm.ArmState
  | 0, s => s
  | n + 1, s => if Arm.read_pc s = pc then s else runUntil pc n (Arm.stepi s)

private def vectorReturn : Except String Unit := do
  let p ← Clif.parse "function %pick_second(i8x16, i8x16) -> i8x16 {\nblock0(v0: i8x16, v1: i8x16):\n    return v1\n}\n"
  let some f := p.funcs.head? | throw "missing witness function"
  let body ← lowerNativeCheckedBody f
  let vc ← prepareChecked body.vcode
  let receipt ← checkNativeReceiptArtifact f 0 (spillAlloc vc)
  let ra : BitVec 64 := 0x10000
  let sp : BitVec 64 := 0x20000
  let first : BitVec 128 := 0xFFEEDDCCBBAA99887766554433221100
  let second : BitVec 128 := 0x00112233445566778899AABBCCDDEEFF
  let s := Arm.set_program Arm.ArmState.default (receipt.bin.program 0)
  let s := Arm.write_sfp 128 1 second (Arm.write_sfp 128 0 first s)
  let s := Arm.write_gpr 64 30 ra (Arm.write_gpr 64 31 sp s)
  let t := runUntil ra 128 s
  unless Arm.read_pc t == ra do
    throw s!"SIMD artifact did not return: {repr (Arm.read_err t)}"
  unless Arm.read_gpr 64 31 t == sp do throw "SIMD artifact did not restore SP"
  unless Arm.read_sfp 128 0 t == second do throw "SIMD ABI return lost or changed vector bits"

#eval IO.ofExcept vectorReturn
