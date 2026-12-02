import FV.Clif.Parse
import FV.E2E.NativeReceiptArtifact
import FV.Backend.Proof.EncodeStep

open Backend E2E

private def runUntil (pc : BitVec 64) : Nat → Arm.ArmState → Arm.ArmState
  | 0, s => s
  | n + 1, s => if Arm.read_pc s = pc then s else runUntil pc n (Arm.stepi s)

private def entrySP : BitVec 64 := 0x20000

private def buildFixture (allocate : VCode → IO RFunc) (src : String) : IO FnBin := do
  let p ← IO.ofExcept (Clif.parse src)
  let some f := p.funcs.head? | throw (IO.userError "missing witness function")
  let prepared ← IO.ofExcept (prepareNativeReceipt f)
  let rf ← allocate prepared.vc
  let receipt ← IO.ofExcept (prepared.emit 0 rf)
  let bin := receipt.bin
  let words := bin.words.set! 0 (bin.words[0]! ^^^ 1)
  if (receipt.checkBinary { bin with words }).isOk then
    throw (IO.userError "native receipt accepted a modified encoded instruction")
  if (receipt.checkBinary { bin with relocs := ⟨0, .call26, "other", 0⟩ :: bin.relocs }).isOk then
    throw (IO.userError "native receipt accepted modified relocation metadata")
  if (receipt.checkBinary { bin with traps := ⟨0, .heapOob⟩ :: bin.traps }).isOk then
    throw (IO.userError "native receipt accepted modified trap metadata")
  pure receipt.bin

private def runEncoded (bin : FnBin) (input : Arm.ArmState) : IO Arm.ArmState := do
  let ra : BitVec 64 := 0x10000
  let s := Arm.set_program input (bin.program 0)
  let s := Arm.write_gpr 64 30 ra (Arm.write_gpr 64 31 entrySP s)
  let t := runUntil ra 128 s
  unless Arm.read_pc t == ra do
    throw (IO.userError s!"SIMD artifact did not return: {repr (Arm.read_err t)}")
  unless Arm.read_gpr 64 31 t == entrySP do throw (IO.userError "SIMD artifact did not restore SP")
  pure t

private def runFixture (allocate : VCode → IO RFunc) (src : String) (input : Arm.ArmState) :
    IO Arm.ArmState := do
  runEncoded (← buildFixture allocate src) input

private def vectorReturn (allocate : VCode → IO RFunc) : IO Unit := do
  let first : BitVec 128 := 0xFFEEDDCCBBAA99887766554433221100
  let second : BitVec 128 := 0x00112233445566778899AABBCCDDEEFF
  let s := Arm.write_sfp 128 1 second (Arm.write_sfp 128 0 first Arm.ArmState.default)
  let t ← runFixture allocate
    "function %pick_second(i8x16, i8x16) -> i8x16 {\nblock0(v0: i8x16, v1: i8x16):\n    return v1\n}\n" s
  unless Arm.read_sfp 128 0 t == second do
    throw (IO.userError "SIMD ABI return lost or changed vector bits")

private def vectorMemory (allocate : VCode → IO RFunc) : IO Unit := do
  let srcAddr : BitVec 64 := 0x30000
  let dstAddr : BitVec 64 := 0x40000
  let bytes : BitVec 128 := 0x0f0e0d0c0b0a09080706050403020100
  let s := Arm.write_mem_bytes 16 srcAddr bytes Arm.ArmState.default
  let s := Arm.write_mem_bytes 18 (dstAddr - 1) (0xab00000000000000000000000000000000cd : BitVec 144) s
  let s := Arm.write_gpr 64 1 dstAddr (Arm.write_gpr 64 0 srcAddr s)
  let t ← runFixture allocate
    "function %copy_q(i64, i64) -> i8x16 {\nblock0(v0: i64, v1: i64):\n    v2 = load.i8x16 notrap v0\n    store notrap v2, v1\n    return v2\n}\n" s
  unless Arm.read_sfp 128 0 t == bytes do throw (IO.userError "SIMD load changed the returned bytes")
  unless Arm.read_mem_bytes 16 srcAddr t == bytes do throw (IO.userError "SIMD copy changed the source bytes")
  unless Arm.read_mem_bytes 18 (dstAddr - 1) t == 0xab0f0e0d0c0b0a09080706050403020100cd do
    throw (IO.userError "SIMD store corrupted bytes or crossed its 16-byte destination")

private def vectorStackArgument (allocate : VCode → IO RFunc) : IO Unit := do
  let tys := String.intercalate ", " (List.replicate 9 "i8x16")
  let params := String.intercalate ", " ((List.range 9).map fun i => s!"v{i}: i8x16")
  let incoming : BitVec 128 := 0x0123456789ABCDEFFEDCBA9876543210
  let s := Arm.write_mem_bytes 16 entrySP incoming Arm.ArmState.default
  let t ← runFixture allocate
    (s!"function %pick_ninth({tys}) -> i8x16 " ++ "{\n" ++ s!"block0({params}):\n    return v8\n" ++ "}\n") s
  unless Arm.read_sfp 128 0 t == incoming && Arm.read_mem_bytes 16 entrySP t == incoming do
    throw (IO.userError "ninth SIMD argument was not returned unchanged from its stack slot")

private def vectorSelectBitcast (allocate : VCode → IO RFunc) : IO Unit := do
  let bin ← buildFixture allocate
    ("function %choose_bits(i32, i8x16, i8x16) -> i32x4 {\n" ++
      "block0(v0: i32, v1: i8x16, v2: i8x16):\n" ++
      "    v3 = select v0, v1, v2\n    v4 = bitcast.i32x4 little v3\n    return v4\n}\n")
  let yes : BitVec 128 := 0x0123456789ABCDEF0011223344556677
  let no : BitVec 128 := 0xFEDCBA9876543210FFEEDDCCBBAA9988
  let s := Arm.write_sfp 128 1 no (Arm.write_sfp 128 0 yes Arm.ArmState.default)
  let y ← runEncoded bin (Arm.write_gpr 64 0 7 s)
  let n ← runEncoded bin s
  unless Arm.read_sfp 128 0 y == yes && Arm.read_sfp 128 0 n == no do
    throw (IO.userError "SIMD select or bitcast changed the chosen bits")

private def runWitnesses (allocate : VCode → IO RFunc) : IO Unit := do
  vectorReturn allocate
  vectorMemory allocate
  vectorStackArgument allocate
  vectorSelectBitcast allocate

#eval runWitnesses (fun vc => pure (spillAlloc vc))

def main (args : List String) : IO Unit := do
  let [bin] := args | throw (IO.userError "expected the lean-regalloc executable path")
  runWitnesses fun vc => do
    let answers ← IO.ofExcept (← runLeanRegalloc bin aarch64Env #[vc])
    let #[answer] := answers | throw (IO.userError "expected exactly one allocator answer")
    IO.ofExcept (answer.bind RAResult.oracle)
