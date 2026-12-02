import FV.Clif.Parse
import FV.E2E.NativeReceiptArtifact
import FV.Backend.Proof.EncodeStep

open Backend E2E

private def runUntil (pc : BitVec 64) : Nat → Arm.ArmState → Arm.ArmState
  | 0, s => s
  | n + 1, s => if Arm.read_pc s = pc then s else runUntil pc n (Arm.stepi s)

private def runFixture (src : String) (input : Arm.ArmState) : Except String Arm.ArmState := do
  let p ← Clif.parse src
  let some f := p.funcs.head? | throw "missing witness function"
  let prepared ← prepareNativeReceipt f
  let receipt ← prepared.emit 0 (spillAlloc prepared.vc)
  let ra : BitVec 64 := 0x10000
  let sp : BitVec 64 := 0x20000
  let s := Arm.set_program input (receipt.bin.program 0)
  let s := Arm.write_gpr 64 30 ra (Arm.write_gpr 64 31 sp s)
  let t := runUntil ra 128 s
  unless Arm.read_pc t == ra do
    throw s!"SIMD artifact did not return: {repr (Arm.read_err t)}"
  unless Arm.read_gpr 64 31 t == sp do throw "SIMD artifact did not restore SP"
  pure t

private def vectorReturn : Except String Unit := do
  let first : BitVec 128 := 0xFFEEDDCCBBAA99887766554433221100
  let second : BitVec 128 := 0x00112233445566778899AABBCCDDEEFF
  let s := Arm.write_sfp 128 1 second (Arm.write_sfp 128 0 first Arm.ArmState.default)
  let t ← runFixture
    "function %pick_second(i8x16, i8x16) -> i8x16 {\nblock0(v0: i8x16, v1: i8x16):\n    return v1\n}\n" s
  unless Arm.read_sfp 128 0 t == second do throw "SIMD ABI return lost or changed vector bits"

#eval IO.ofExcept vectorReturn

private def vectorMemory : Except String Unit := do
  let srcAddr : BitVec 64 := 0x30000
  let dstAddr : BitVec 64 := 0x40000
  let bytes : BitVec 128 := 0x0f0e0d0c0b0a09080706050403020100
  let s := Arm.write_mem_bytes 16 srcAddr bytes Arm.ArmState.default
  let s := Arm.write_mem_bytes 18 (dstAddr - 1) (0xab00000000000000000000000000000000cd : BitVec 144) s
  let s := Arm.write_gpr 64 1 dstAddr (Arm.write_gpr 64 0 srcAddr s)
  let t ← runFixture
    "function %copy_q(i64, i64) -> i8x16 {\nblock0(v0: i64, v1: i64):\n    v2 = load.i8x16 notrap v0\n    store notrap v2, v1\n    return v2\n}\n" s
  unless Arm.read_sfp 128 0 t == bytes do throw "SIMD load changed the returned bytes"
  unless Arm.read_mem_bytes 16 srcAddr t == bytes do throw "SIMD copy changed the source bytes"
  unless Arm.read_mem_bytes 18 (dstAddr - 1) t == 0xab0f0e0d0c0b0a09080706050403020100cd do
    throw "SIMD store corrupted bytes or crossed its 16-byte destination"

#eval IO.ofExcept vectorMemory
