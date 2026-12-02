import FV.Isle.Interp
import FV.Backend.MInst

/-!
# Instruction selection by interpreting Cranelift's ISLE rules (M4, unproven)

`Isle.Interp.run` (the generic ISLE interpreter) is instantiated with

* values `Backend.V` (CLIF instructions/values, registers, ISLE enum data, opaque operands);
* the lowering state `LState` (vreg allocator, instructions emitted for the current CLIF
  instruction, outgoing-argument area size);
* `sem ctx : Isle.Sem V LState`: ISLE constants, and Lean definitions of every Rust extern
  helper the rules reach (`externCtor` / `externExtract`). Each helper is a transcription of
  the Rust function named in `docs/contracts/backend.md` (table "Extern helpers"), from
  cranelift-codegen 0.136.1 (`isle_prelude.rs`, `machinst/isle.rs`, `machinst/lower.rs`,
  `machinst/abi.rs`, `isa/aarch64/lower/isle.rs`, `isa/aarch64/abi.rs`, the generated
  `isle_numerics.rs`).

The driver (`lowerFunction`) plays the part of `machinst/lower.rs`:

* every CLIF value gets a virtual register up front (`value_regs`); the registers `lower`
  returns for an instruction's results become aliases of those (`set_vreg_alias`);
* blocks are lowered in layout order and, within a block, **top-down** (Cranelift goes
  bottom-up so that it can sink loads into their single use and skip dead pure
  instructions). Here `is_sinkable_inst` always fails and `opportunistic_def` is a no-op,
  both of which are valid behaviours of the Rust helpers (they only enable optimisations),
  and every instruction is lowered, dead or not;
* block parameters stay block parameters (`VBlock.params`, the CLIF parameters' vregs) and
  branch arguments are attached to the `jump` that passes them (`VBlock.branchArgs`), as in
  Cranelift's `VCode`; `brif`/`br_table` edges with arguments get their own edge block
  (a `jump` with the arguments). The allocator turns them into parallel moves
  (`StackAlloc.lowerBlockArgs` for the stack-slot allocator, regalloc2 for the other);
* the entry block starts with Cranelift's `Args` pseudo-instruction (register arguments) and
  loads of stack arguments, as `gen_arg_setup` does.

The result is `VCode`: blocks of `MInst` over virtual registers.
-/

namespace Backend

open Isle Isle.Aarch64

/-! ## The lowering context (read-only DFG view) -/

/-- One CLIF instruction of the function being lowered. -/
structure IInfo where
  /-- The `InstructionData` value the rules match. -/
  data : V
  results : List Nat
  resTys : List CTy
  /-- The CLIF instruction (`none` for terminators). -/
  clif : Option Clif.Inst
  deriving Inhabited

/-- Read-only lowering context: the function's DFG and the pre-assigned value registers. -/
structure Ctx where
  func : Clif.Function
  insts : Array IInfo
  valTy : Array (Option CTy)
  valDef : Array (Option Nat)
  valReg : Array (Option Reg)
  /-- Offset of each explicit stack slot in the slot region (`sized_stackslot_offset`). -/
  slotOff : List (Nat × Nat)
  /-- While lowering a `try_call`: the vregs of its return values and of its exception
  payloads (`Lower::try_call_rets` / `try_call_payloads`), for `gen_try_call_rets`. -/
  tryRegs : List Reg × List Reg := ([], [])

/-- The mutable lowering state threaded through extern constructors. -/
structure LState where
  nextVreg : Nat
  classes : Array RegClass
  emitted : Array MInst := #[]
  /-- Size of the outgoing stack-argument area (`accumulate_outgoing_args_size`). -/
  outgoing : Nat := 0
  deriving Inhabited

def LState.fresh (st : LState) (cls : RegClass) : Reg × LState :=
  (.vreg st.nextVreg cls, { st with nextVreg := st.nextVreg + 1, classes := st.classes.push cls })

def LState.emit (st : LState) (i : MInst) : LState := { st with emitted := st.emitted.push i }

/-! ## CLIF → ISLE data -/

def opcodeV (name : String) : V := mkVariant tyOpcode name
def instDataV (fmt : String) (fs : List V) : V := mkVariant tyInstData fmt fs

def intccName : Clif.IntCC → String
  | .eq => "Equal" | .ne => "NotEqual" | .slt => "SignedLessThan"
  | .sge => "SignedGreaterThanOrEqual" | .sgt => "SignedGreaterThan"
  | .sle => "SignedLessThanOrEqual" | .ult => "UnsignedLessThan"
  | .uge => "UnsignedGreaterThanOrEqual" | .ugt => "UnsignedGreaterThan"
  | .ule => "UnsignedLessThanOrEqual"

/-- `lower_condcode`, on the variant index of an ISLE `IntCC` value. -/
def condOfIntCC : Nat → Option Cond
  | VIdx.IntCC.Equal => some .eq | VIdx.IntCC.NotEqual => some .ne
  | VIdx.IntCC.SignedGreaterThanOrEqual => some .ge | VIdx.IntCC.SignedGreaterThan => some .gt
  | VIdx.IntCC.SignedLessThanOrEqual => some .le | VIdx.IntCC.SignedLessThan => some .lt
  | VIdx.IntCC.UnsignedGreaterThanOrEqual => some .hs | VIdx.IntCC.UnsignedGreaterThan => some .hi
  | VIdx.IntCC.UnsignedLessThanOrEqual => some .ls | VIdx.IntCC.UnsignedLessThan => some .lo
  | _ => none

def binaryOpcode : Clif.BinaryOp → Option String
  | .iadd => "Iadd" | .isub => "Isub" | .imul => "Imul" | .umulhi => "Umulhi"
  | .smulhi => "Smulhi" | .band => "Band" | .bor => "Bor" | .bxor => "Bxor"
  | .ishl => "Ishl" | .ushr => "Ushr" | .sshr => "Sshr" | .rotl => "Rotl" | .rotr => "Rotr"
  | .smin => "Smin" | .smax => "Smax" | .umin => "Umin" | .umax => "Umax"
  | _ => none

def unaryOpcode : Clif.UnaryOp → Option String
  | .ineg => "Ineg" | .bnot => "Bnot" | .clz => "Clz" | .ctz => "Ctz" | .popcnt => "Popcnt"
  | .bswap => "Bswap" | .bitrev => "Bitrev"
  | _ => none

/-- The `AtomicRmwOp` variant name of a CLIF `atomic_rmw` operation. -/
def rmwOpName : Clif.AtomicRmwOp → Option String
  | .add => some "Add" | .sub => some "Sub" | .and => some "And" | .nand => some "Nand"
  | .or => some "Or" | .xor => some "Xor" | .xchg => some "Xchg"
  | .umin => some "Umin" | .umax => some "Umax" | .smin => some "Smin" | .smax => some "Smax"

def divOpcode : Clif.DivOp → String
  | .udiv => "Udiv" | .sdiv => "Sdiv" | .urem => "Urem" | .srem => "Srem"

def loadOpcode : Clif.LoadOp → String
  | .load => "Load" | .uload8 => "Uload8" | .sload8 => "Sload8" | .uload16 => "Uload16"
  | .sload16 => "Sload16" | .uload32 => "Uload32" | .sload32 => "Sload32"

def storeOpcode : Clif.StoreOp → String
  | .store => "Store" | .istore8 => "Istore8" | .istore16 => "Istore16"
  | .istore32 => "Istore32"

/-- S11f: the `Opcode` of a two-operand float operation whose `lower` root is in the closure
(`InstructionData::Binary`). -/
def fBinaryOpcode : Clif.FOp → Option String
  | .fadd => "Fadd" | .fsub => "Fsub" | .fmul => "Fmul" | .fdiv => "Fdiv" | .fmin => "Fmin"
  | .fmax => "Fmax"
  | _ => none

/-- S11f: the `Opcode` of a one-operand float operation whose `lower` root is in the closure
(`InstructionData::Unary`). -/
def fUnaryOpcode : Clif.FOp → Option String
  | .sqrt => "Sqrt" | .fneg => "Fneg" | .fabs => "Fabs" | .fpromote => "Fpromote"
  | .fdemote => "Fdemote" | .ceil => "Ceil" | .floor => "Floor" | .trunc => "Trunc"
  | .nearest => "Nearest"
  | _ => none

/-- S11f: the controlling types at which `instData` accepts a float operation: `fpromote.f64`,
`fdemote.f32`, the others at `f32`/`f64` (`isArithFloat`: not the move-only `f16`). -/
def fTyOk : Clif.FOp → Clif.Ty → Bool
  | .fpromote, ty => ty == .f64
  | .fdemote, ty => ty == .f32
  | _, ty => ty.isArithFloat

/-- S11f-cvt: the `Opcode` of a float/integer conversion whose `lower` root is in the closure
(`InstructionData::Unary`; an integer operand or an integer result, so kept apart from
`fUnaryOpcode`'s float → float operations). -/
def fCvtOpcode : Clif.FOp → Option String
  | .fcvtFromUint => "FcvtFromUint" | .fcvtFromSint => "FcvtFromSint"
  | .fcvtToUintSat => "FcvtToUintSat" | .fcvtToSintSat => "FcvtToSintSat"
  | _ => none

/-- S11f-cvt: the controlling types at which `instData` accepts a conversion: `fcvt_from_*` at
`f32`/`f64`, the saturating `fcvt_to_*_sat` at `i32`/`i64` (their `i8`/`i16` clamp is not
proven). -/
def fCvtTyOk : Clif.FOp → Clif.Ty → Bool
  | .fcvtToUintSat, ty | .fcvtToSintSat, ty => ty == .i32 || ty == .i64
  | _, ty => ty.isArithFloat

/-- S11f: the ISLE `FloatCC` variant name of an `fcmp` condition. -/
def floatccName : Clif.FloatCC → String
  | .eq => "Equal" | .ne => "NotEqual" | .lt => "LessThan" | .le => "LessThanOrEqual"
  | .gt => "GreaterThan" | .ge => "GreaterThanOrEqual" | .ord => "Ordered"
  | .uno => "Unordered" | .one => "OrderedNotEqual" | .ueq => "UnorderedOrEqual"
  | .ult => "UnorderedOrLessThan" | .ule => "UnorderedOrLessThanOrEqual"
  | .ugt => "UnorderedOrGreaterThan" | .uge => "UnorderedOrGreaterThanOrEqual"

/-- S11f: the `fcmp` conditions `instData` accepts: those `emit_fcmp` tests with one Arm
condition (`fp_cond_code`). `one`/`ueq` give a `CondResult.Or` (two conditions), outside the
proven condition shapes (`Proof.CondShape`). -/
def fccOk : Clif.FloatCC → Bool
  | .one | .ueq => false
  | _ => true

/-- The `Imm64` of `iconst.ty imm`: the reader masks it to the type's width
(`InstructionData::mask_immediates`), so it is the zero-extended value as an `i64`. -/
def imm64OfIconst (ty : Clif.Ty) (imm : BitVec ty.width) : Int :=
  if ty.width < 64 then imm.toNat else imm.toInt

/-- Integer types of E: `i8..i64` (not `i128`, no floats). -/
def eTy (ty : Clif.Ty) : Bool := ty.isInt && ty != .i128

/-- Types of the values the lowering keeps in registers: the integer types of E and
`f32`/`f64` (in a V register; `isArithFloat`, not `f16`). Also the movement predicate of S11e4:
the types at which `instData` accepts the data-movement instructions (`f32const`/`f64const`,
`load`/`store` of the full width, `select`, `bitcast`); `eTy` stays the predicate of the integer
operations. -/
def valTyOk (ty : Clif.Ty) : Bool := eTy ty || ty.isArithFloat

/-- Register-sized values admitted by the opt-in native Q lowering context. -/
def nativeQValTyOk (ty : Clif.Ty) : Bool :=
  valTyOk ty || (match ty with | .vec sh => sh.width == 128 | _ => false)

/-- The register class of a value of type `t` (`regClass?`; `.int` where it has none). -/
def CTy.valClass (t : CTy) : RegClass := (t.regClass?).getD .int

/-- A signature with integer parameters and returns only: the remaining interim restriction of
the typed calls (S11e5a). A `call` is typed (`f32`/`f64` parameters and returns in v0..v7,
`sigArgLocs`/`retRegsC`), but `instData` still rejects a `call_indirect` and `exnTableOpnd` a
`try_call`/`try_call_indirect` whose signature has an `f32`/`f64` parameter or return:
`Compile.functionE` does not constrain `f.sigDecls`, so such a call would put float values
into the integer driver model (`DriverCheck`), and a `try_call`'s returns wait for a typed
`LowerTryOk` (`docs/plans/floats.md`, S11e5). -/
def sigIntB (s : Clif.Signature) : Bool :=
  s.params.all (·.ty.isInt) && s.returns.all (·.ty.isInt)

/-- Calling conventions with the AAPCS64 argument/return locations and clobbers:
`system_v` (also the default of signatures without one) and `fast`, which Cranelift 0.136.1
treats identically on aarch64 (`compute_arg_locs` and `get_regs_clobbered_by_call` only
distinguish `tail`, `winch`, `preserve_all`, `apple_aarch64`). -/
def aapcsConv (c : Option Clif.CallConv) : Bool :=
  c.isNone || c == some .systemV || c == some .fast

/-- The opt-in indirect-call path extends only AAPCS64 signatures carrying a Q vector. -/
def nativeQIndirectSig (s : Clif.Signature) : Bool :=
  let values := s.params ++ s.returns
  aapcsConv s.callConv && values.any (·.ty.isVec) &&
    values.all (fun p => p.purpose == .normal && nativeQValTyOk p.ty)

/-- Text of an instruction for error messages. -/
def instText (i : Clif.Inst) : String := Clif.Print.inst (fun _ => none) i

/-- The opcode of a constant of type `ty` for error messages: `f16const`/`f32const`/`f64const`
at a float type (the parser stores them as `Inst.iconst`), else `iconst.ty` (#1069). -/
def constText (ty : Clif.Ty) : String :=
  if ty.isFloat then s!"{ty.name}const" else s!"iconst.{ty.name}"

/-- `InstructionData` of a non-terminator instruction of E (an error with the reason if the
instruction is outside E). The float data movement of S11e4 (`valTyOk`): `f32const`/`f64const`
(`UnaryIeee32`/`UnaryIeee64` with the literal's bit pattern, as Cranelift's `Ieee32::bits`),
`load`/`store` of a whole `f32`/`f64`, `select` of floats and `bitcast` (`LoadNoOffset` with
its `MemFlags`, as `InstructionData::LoadNoOffset`). The float arithmetic of S11f whose roots
are proven (`fBinaryOpcode`, `fUnaryOpcode`): `Binary`/`Unary` with the opcode, as Cranelift's
`InstructionData`; `fcmp` of `f32`/`f64` at a condition of `fccOk` (`FloatCompare`). The
conversions of S11f-cvt (`fCvtOpcode`, at `fCvtTyOk`): `Unary` with the opcode. -/
def instData (f : Clif.Function) (inst : Clif.Inst) (allowQMem : Bool := false) : Except String V :=
  match inst with
  | .iconst ty imm =>
    if eTy ty then pure (instDataV "UnaryImm" [opcodeV "Iconst", .int (imm64OfIconst ty imm)])
    else if ty = .f32 then pure (instDataV "UnaryIeee32" [opcodeV "F32const", .int imm.toNat])
    else if ty = .f64 then pure (instDataV "UnaryIeee64" [opcodeV "F64const", .int imm.toNat])
    else throw (constText ty)
  | .unary op ty x =>
    match unaryOpcode op with
    | some n =>
      if !eTy ty then throw s!"{n}.i128"
      -- the verifier rejects `bswap.i8` (`clif-subset.md`: `bswap` at i16..i64)
      else if op == .bswap && ty == .i8 then throw "bswap.i8"
      else pure (instDataV "Unary" [opcodeV n, .value x])
    | none => throw s!"`{instText (.unary op ty x)}` is not in E"
  | .binary op ty x y =>
    match binaryOpcode op with
    | some n =>
      if eTy ty then pure (instDataV "Binary" [opcodeV n, .values [x, y]]) else throw s!"{n}.i128"
    | none => throw s!"`{instText (.binary op ty x y)}` is not in E"
  | .div op ty x y =>
    if eTy ty then pure (instDataV "Binary" [opcodeV (divOpcode op), .values [x, y]])
    else throw "division at i128"
  | .icmp cc ty x y =>
    if eTy ty then
      pure (instDataV "IntCompare" [opcodeV "Icmp", .values [x, y], mkVariant tyIntCC (intccName cc)])
    else throw "icmp.i128"
  | .extend op ty x =>
    if eTy ty then
      pure (instDataV "Unary" [opcodeV (if op == .uextend then "Uextend" else "Sextend"), .value x])
    else throw "extend to i128"
  | .ireduce ty x => if eTy ty then pure (instDataV "Unary" [opcodeV "Ireduce", .value x])
    else throw "ireduce.i128"
  | .load op ty flags p off =>
    if !eTy ty && !(((allowQMem && ty.isVec && ty.width == 128) || ty.isArithFloat) && op == .load) then
      throw s!"load.{ty.name}"
    else if flags.endianness == some .big then throw "big-endian load"
    else pure (instDataV "Load" [opcodeV (loadOpcode op), .value p, .op (.memFlags flags), .int off])
  | .store op ty flags x p off =>
    if !eTy ty && !(((allowQMem && ty.isVec && ty.width == 128) || ty.isArithFloat) && op == .store) then
      throw s!"store.{ty.name}"
    else if flags.endianness == some .big then throw "big-endian store"
    else pure (instDataV "Store"
      [opcodeV (storeOpcode op), .values [x, p], .op (.memFlags flags), .int off])
  | .select ty c x y =>
    if valTyOk ty || (allowQMem && ty.isVec && ty.width == 128) then
      pure (instDataV "Ternary" [opcodeV "Select", .values [c, x, y]])
    else throw s!"select.{ty.name}"
  | .bitcast ty flags x =>
    if valTyOk ty || (allowQMem && ty.isVec && ty.width == 128 && flags.endianness != some .big) then
      pure (instDataV "LoadNoOffset" [opcodeV "Bitcast", .value x, .op (.memFlags flags)])
    else throw s!"bitcast.{ty.name}"
  | .nop => pure (instDataV "NullAry" [opcodeV "Nop"])
  | .symbolValue ty gv =>
    if ty != .i64 then throw "symbol_value with a non-i64 address type"
    else match f.globals.lookup gv with
      | some (.symbol ..) =>
        pure (instDataV "UnaryGlobalValue" [opcodeV "SymbolValue", .op (.globalValue gv)])
      | some _ => throw s!"symbol_value of gv{gv}, which is not a `symbol`"
      | none => throw s!"unknown gv{gv}"
  | .stackAddr _ slot off =>
    pure (instDataV "StackAddr" [opcodeV "StackAddr", .op (.stackSlot slot), .int off])
  | .call fn args =>
    match f.extern? fn with
    | some ext =>
      if aapcsConv ext.sig.callConv then
        pure (instDataV "Call" [opcodeV "Call", .values args, .op (.funcRef fn)])
      else throw s!"call with calling convention {repr ext.sig.callConv}"
    | none => throw s!"unknown fn{fn}"
  | .callIndirect sig callee args =>
    match f.sigDecls.lookup sig with
    | some s =>
      if sigIntB s || (allowQMem && nativeQIndirectSig s) then
        pure (instDataV "CallIndirect"
          [opcodeV "CallIndirect", .values (callee :: args), .op (.sig s)])
      else throw "call_indirect with f32/f64 parameters or returns"
    | none => throw s!"call_indirect of undeclared sig{sig}"
  | .funcAddr ty fn =>
    if ty != .i64 then throw "func_addr with a non-i64 address type"
    else pure (instDataV "FuncAddr" [opcodeV "FuncAddr", .op (.funcRef fn)])
  -- `bmask`, `fence` and the atomic opcodes lower via Cranelift's non-LSE rules (cg_clif's
  -- `has_lse = 0`; `atomic_rmw`/`atomic_cas` as LL/SC loops).
  | .bmask ty x =>
    if eTy ty then pure (instDataV "Unary" [opcodeV "Bmask", .value x]) else throw "bmask.i128"
  | .atomicLoad ty flags p =>
    if !eTy ty then throw "atomic_load.i128"
    else if flags.endianness == some .big then throw "big-endian atomic_load"
    else pure (instDataV "LoadNoOffset" [opcodeV "AtomicLoad", .value p, .op (.memFlags flags)])
  | .atomicStore ty flags x p =>
    if !eTy ty then throw "atomic_store.i128"
    else if flags.endianness == some .big then throw "big-endian atomic_store"
    else pure (instDataV "StoreNoOffset"
      [opcodeV "AtomicStore", .values [x, p], .op (.memFlags flags)])
  | .atomicRmw op ty flags p x =>
    if !eTy ty then throw "atomic_rmw.i128"
    else if flags.endianness == some .big then throw "big-endian atomic_rmw"
    else match rmwOpName op with
      | some n => pure (instDataV "AtomicRmw"
        [opcodeV "AtomicRmw", .values [p, x], .op (.memFlags flags), mkVariant tyAtomicRmwOp n])
      | none => throw "unsupported atomic_rmw operation"
  | .atomicCas ty flags p e x =>
    if !eTy ty then throw "atomic_cas.i128"
    else if flags.endianness == some .big then throw "big-endian atomic_cas"
    else pure (instDataV "AtomicCas"
      [opcodeV "AtomicCas", .values [p, e, x], .op (.memFlags flags)])
  | .fence => pure (instDataV "NullAry" [opcodeV "Fence"])
  -- `tls_value` (inside `E2E.backend_correct_final` under the TLSDESC hook contract `TlsOk`):
  -- lowered by Cranelift's `tls_model=elf_gd` rule. Cranelift's rule drops the symbol's offset,
  -- so one is rejected.
  | .tlsValue ty gv =>
    if ty != .i64 then throw "tls_value with a non-i64 address type"
    else match f.globals.lookup gv with
      | some (.tlsSymbol _ 0 _) =>
        pure (instDataV "UnaryGlobalValue" [opcodeV "TlsValue", .op (.tlsGlobalValue gv)])
      | some (.tlsSymbol ..) => throw s!"tls_value of gv{gv}, a tls symbol with an offset"
      | some _ => throw s!"tls_value of gv{gv}, which is not a `symbol tls`"
      | none => throw s!"unknown gv{gv}"
  | .float op ty args =>
    match args with
    | [x, y] =>
      match fBinaryOpcode op with
      | some n =>
        if fTyOk op ty then pure (instDataV "Binary" [opcodeV n, .values [x, y]])
        else throw s!"{n}.{ty.name}"
      | none =>
        match op with
        | .fcmp cc =>
          if ty.isArithFloat && fccOk cc then
            pure (instDataV "FloatCompare"
              [opcodeV "Fcmp", .values [x, y], mkVariant TyId.FloatCC (floatccName cc)])
          else throw s!"fcmp.{ty.name} {cc.name}"
        -- #35: `fcopysign` at `f32`/`f64` (`lower.isle:685`, `fcopy_sign`'s scalar rule
        -- `inst.isle:4612`: `ushr` + `sli`); the vector rule is outside E
        | .fcopysign =>
          if ty.isArithFloat then pure (instDataV "Binary" [opcodeV "Fcopysign", .values [x, y]])
          else throw s!"Fcopysign.{ty.name}"
        | _ => throw s!"`{op.name}` with two operands is not in the lowering"
    | [x] =>
      match fUnaryOpcode op with
      | some n =>
        if fTyOk op ty then pure (instDataV "Unary" [opcodeV n, .value x])
        else throw s!"{n}.{ty.name}"
      | none =>
        match fCvtOpcode op with
        | some n =>
          if fCvtTyOk op ty then pure (instDataV "Unary" [opcodeV n, .value x])
          else throw s!"{n}.{ty.name}"
        | none => throw s!"`{op.name}` with one operand is not in the lowering"
    | _ =>
      match op with
      -- #35: `fma` of three operands at `f32`/`f64` (`InstructionData::Ternary`;
      -- `lower.isle:608`/`609`, the helpers' scalar rules `fmadd`/`fmsub`/`fnmadd`/`fnmsub`);
      -- the vector rules are outside E
      | .fma =>
        match args with
        | [x, y, z] =>
          if ty.isArithFloat then pure (instDataV "Ternary" [opcodeV "Fma", .values [x, y, z]])
          else throw s!"Fma.{ty.name}"
        | _ => throw s!"`fma` with {args.length} operands is not in the lowering"
      | _ => throw s!"`{op.name}` is not in the lowering"
  | i => throw s!"`{instText i}` is not in E"

/-! ## ABI (`isa/aarch64/abi.rs` `compute_arg_locs`, AAPCS64 / `system_v`)

Typed placement: an integer value goes in the next of x0..x7, an `f32`/`f64` value in the next
of v0..v7, with separate counters (Cranelift's `next_xreg`/`next_vreg`); a parameter that finds
no register of its class goes to the stack. `sigArgLocs` (entry and calls) and `abiRetRegs`
(returns) are that placement. On a signature with integer parameters only it is the
x-register placement `argLocs` (`Proof.sigArgLocs_eq`), on integer returns `retRegs`
(`Proof.abiRetRegs_int`). -/

inductive ArgLoc where
  | reg (r : Reg)
  | stack (off : Nat)
  deriving Repr, Inhabited, BEq

def alignTo (n a : Nat) : Nat := (n + a - 1) / a * a

/-- The register class AAPCS64 passes a value of type `t` in (`rc_for_type`): an integer in an
X register, an `f32`/`f64` in (the low lanes of) a V register. -/
def tyClass (t : Clif.Ty) : RegClass := if t.isInt then .int else .float

/-- One value of `argLocsC` (`compute_arg_locs`' loop body for a single-register value), on
(locations, next X register, next V register, next stack offset): a value of class `.int`
takes `x nx` while `nx < 8`, one of class `.float` takes `v nv` while `nv < 8`; otherwise an
8-byte-minimum naturally aligned stack slot. -/
def argLocStep (q : Array ArgLoc × Nat × Nat × Nat) (p : RegClass × Nat) :
    Array ArgLoc × Nat × Nat × Nat :=
  let size := max p.2 8
  let off := alignTo q.2.2.2 size
  match p.1 with
  | .int =>
    if q.2.1 < 8 then (q.1.push (.reg (.x q.2.1)), q.2.1 + 1, q.2.2.1, q.2.2.2)
    else (q.1.push (.stack off), q.2.1, q.2.2.1, off + size)
  | .float =>
    if q.2.2.1 < 8 then (q.1.push (.reg (.v q.2.2.1)), q.2.1, q.2.2.1 + 1, q.2.2.2)
    else (q.1.push (.stack off), q.2.1, q.2.2.1, off + size)

/-- Argument locations for values of the given register classes and byte sizes
(`compute_arg_locs`): x0..x7 for integers and v0..v7 for floats (separate counters), then
8-byte (at least) naturally aligned stack slots; and the stack-argument space rounded up to
16. -/
def argLocsC (ps : List (RegClass × Nat)) : List ArgLoc × Nat :=
  let q := ps.foldl argLocStep (#[], 0, 0, 0)
  (q.1.toList, alignTo q.2.2.2 16)

/-- Argument locations for integer parameters of the given byte sizes: `x0..x7`, then 8-byte
(at least) naturally aligned stack slots; and the stack-argument space rounded up to 16. The
integer specialisation of `argLocsC` (`Proof.argLocsC_int`). -/
def argLocs (bytes : List Nat) : List ArgLoc × Nat :=
  let (locs, _, stack) := bytes.foldl (init := (#[], 0, 0)) fun (acc, nx, st) b =>
    if nx < 8 then (acc.push (.reg (.x nx)), nx + 1, st)
    else
      let size := max b 8
      let off := alignTo st size
      (acc.push (.stack off), nx, off + size)
  (locs.toList, alignTo stack 16)

/-- Return registers for values of the given classes (`compute_arg_locs` on the returns): an
integer in the next of x0..x7, a float in the next of v0..v7 (separate counters, next `x nx`
and `v nv`); `none` when a class runs out of its 8 registers (a Cranelift error without
`enable_multi_ret_implicit_sret`). -/
def retRegsC : List RegClass → Nat → Nat → Option (List Reg)
  | [], _, _ => some []
  | .int :: cs, nx, nv => if nx < 8 then (retRegsC cs (nx + 1) nv).map (.x nx :: ·) else none
  | .float :: cs, nx, nv => if nv < 8 then (retRegsC cs nx (nv + 1)).map (.v nv :: ·) else none

/-- Return registers of `n` integer values: `x0..x7` (more than 8 return values is a Cranelift
error without `enable_multi_ret_implicit_sret`). The integer specialisation of `retRegsC`
(`Proof.retRegsC_int`). -/
def retRegs (n : Nat) : Option (List Reg) :=
  if n ≤ 8 then some ((List.range n).map .x) else none

/-- The X register of ABI return `j` when the first `k` ABI returns are the declared (CLIF)
ones: x`j` for those, **x8** for the one after them, the struct pointer of an `sret`
signature without returns (`sigRets`). Cranelift's aarch64 `compute_arg_locs` assigns a
`StructReturn` slot to x8 for the returns as for the parameters (`isa/aarch64/abi.rs:255-270`
in cranelift-codegen 0.135.0), `from_func_sig` makes the `sret` parameter that signature's only
return (`machinst/abi.rs:902`), and `Lower::gen_return` returns `sret_reg` there; AAPCS64 itself
does not require x0 (or x8) to hold the pointer on return. -/
def retX (k j : Nat) : Reg := .x (if j < k then j else 8)

/-- Return registers for values of the classes `cs` whose first `k` are declared returns: those
as `retRegsC` places them, the rest (the struct pointer of an `sret` signature, `retX`) in x8. -/
def retRegsK (k : Nat) (cs : List RegClass) : Option (List Reg) :=
  (retRegsC (cs.take k) 0 0).map (· ++ List.replicate (cs.length - k) (.x 8))

/-- The byte sizes of the parameters of a signature as AAPCS64 places them
(`compute_arg_locs`): a `normal`/`vmctx` parameter of an integer or float type takes the next
register of its class (`tyClass`), then 8-byte-minimum naturally aligned stack slots; a
**`sret`** parameter is the hidden struct-return pointer, in **x8** (Cranelift's aarch64
`compute_arg_locs`: the sret slot does not consume the x0..x7 sequence and must be
pointer-sized). -/
def sigArgBytes (p : Clif.AbiParam) : Except String Nat :=
  if p.ty == .i128 then throw "i128 parameter"
  else if p.ty.isVec then throw "vector parameter outside the scalar ABI"
  else match p.purpose with
    | .normal | .vmctx => pure p.ty.bytes
    | .sret => if p.ty == .i64 then pure 8 else throw "sret parameter must be i64"
    | _ => throw "special-purpose parameter (sarg)"

def sigArgs (s : Clif.Signature) : Except String (List Nat) :=
  s.params.mapM sigArgBytes

/-- AAPCS64 short-vector parameters occupy one SIMD register or a naturally
aligned 16-byte stack argument. Scalar and special-purpose checks are unchanged. -/
def nativeQArgBytes (p : Clif.AbiParam) : Except String Nat :=
  match p.ty with
  | .vec sh =>
    if sh.width == 128 && p.purpose == .normal then pure 16
    else throw "native vector parameter must be a normal 128-bit argument"
  | _ => sigArgBytes p

/-- One step of `paramLocs`' placement of the parameters of an `sret` signature: the `sret`
parameter in x8, every other parameter at the next location of `rest` (`argLocsC` of the
non-`sret` parameters). -/
def sretLocStep (q : Array ArgLoc × List ArgLoc) (p : Clif.AbiParam) : Array ArgLoc × List ArgLoc :=
  if p.purpose == .sret then (q.1.push (.reg (.x 8)), q.2)
  else match q.2 with
    | l :: r => (q.1.push l, r)
    | [] => (q.1, [])

/-- The locations of parameters `ps` of byte sizes `bytes`: `argLocsC` over the non-`sret`
parameters (class `tyClass` of their type), with every `sret` parameter in x8 (in parameter
order). The `sret` parameter does not take a slot of the x0..x7 sequence: the next normal
integer parameter still goes in x0 (Cranelift's aarch64 `compute_arg_locs`). -/
def paramLocs (ps : List Clif.AbiParam) (bytes : List Nat) : Except String (List ArgLoc × Nat) := do
  if ps.any (·.purpose == .sret) then
    let normal := ((ps.zip bytes).filter (!·.1.purpose == .sret)).map fun q => (tyClass q.1.ty, q.2)
    let locs := (ps.foldl sretLocStep (#[], (argLocsC normal).1)).1
    if locs.size != ps.length then throw "sigArgLocs: length"
    pure (locs.toList, (argLocsC normal).2)
  else pure (argLocsC ((ps.zip bytes).map fun q => (tyClass q.1.ty, q.2)))

/-- **The AAPCS64 argument locations of a signature** (`compute_arg_locs`): `paramLocs` with
the `sigArgs` sizes; integer parameters in x0..x7, `f32`/`f64` ones in v0..v7, an `sret`
parameter in x8, then the stack. -/
def sigArgLocs (s : Clif.Signature) : Except String (List ArgLoc × Nat) := do
  let bytes ← sigArgs s
  paramLocs s.params bytes

/-- The locations of the parameters of `s` (`sigArgLocs`: x0..x7, an `sret` parameter in x8,
then the outgoing stack area; empty where `sigArgLocs` fails). -/
def locsOf (s : Clif.Signature) : List ArgLoc :=
  match sigArgLocs s with
  | .ok (locs, _) => locs
  | .error _ => []

/-- The size of the stack-argument area of a call of `s` (`sigArgLocs`, a multiple of 16; the
lowering's `gen_call_info` raises the outgoing area to it). -/
def stackBytes (s : Clif.Signature) : Nat :=
  match sigArgLocs s with
  | .ok (_, n) => n
  | .error _ => 0

/-- The (offset, byte size) of the stack-passed parameters, in parameter order. -/
def stackSlots (locs : List ArgLoc) (bytes : List Nat) : List (Nat × Nat) :=
  (locs.zip bytes).filterMap fun q => match q.1 with
    | .stack off => some (off, q.2)
    | .reg _ => none

/-- Slots in increasing, non-overlapping order, all at or above `lo` and inside `[0, S)`. -/
def slotsOk : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (off, b) :: rest, lo, S => decide (lo ≤ off ∧ off + b ≤ S) && slotsOk rest (off + b) S

/-- Native argument pins exclude control registers and include x8 for sret. -/
def nativeQArgLocB : ArgLoc → Bool
  | .reg (.x n) => n < 9
  | .reg (.v n) => n < 8
  | .stack _ => true
  | _ => false

/-- Check native argument arity, stack separation and physical pins. -/
def nativeQLayoutB (s : Clif.Signature) (bytes : List Nat) (locs : List ArgLoc) (area : Nat) : Bool :=
  locs.length == s.params.length && bytes.length == s.params.length &&
    area % 16 == 0 && slotsOk (stackSlots locs bytes) 0 area && locs.all nativeQArgLocB

def nativeQParamLocs (s : Clif.Signature) (bytes : List Nat) : Except String (List ArgLoc × Nat) := do
  let (locs, area) ← paramLocs s.params bytes
  if nativeQLayoutB s bytes locs area then pure (locs, area)
  else throw "invalid native Q argument layout"

/-- Select the checked argument layout for opt-in Q lowering without widening the scalar ABI. -/
def sigArgLocsWithQMem (allowQMem : Bool) (s : Clif.Signature) : Except String (List ArgLoc × Nat) :=
  if allowQMem then do
    let bytes ← s.params.mapM nativeQArgBytes
    nativeQParamLocs s bytes
  else sigArgLocs s

/-- No parameter of `s` is an `f16` (#35, interim: the lowering of an `f16` call argument is not
proven yet; `stackArgStore` has no 2-byte float store). -/
def sigNoF16 (s : Clif.Signature) : Bool :=
  s.params.all (·.ty != .f16)

/-- The stack-argument layout of `s` (`sigArgLocs`) is well formed: the stack-passed parameters
occupy non-overlapping byte ranges of the stack-argument area, in parameter order (a
translation-validation check of `argLocs`; `lowerCheck` checks it for every call); and no
parameter is an `f16` (`sigNoF16`). -/
def stackLayoutOk (s : Clif.Signature) : Bool :=
  (match sigArgLocs s, sigArgs s with
    | .ok (locs, S), .ok bytes => slotsOk (stackSlots locs bytes) 0 S
    | _, _ => false) && sigNoF16 s

/-- The returns of a signature as the ABI sees them (`from_func_sig` /
`ensure_struct_return_ptr_is_returned`, which is `keep in sync` in Cranelift's abi.rs): a
signature with an `sret` parameter and no returns returns the struct pointer (in x8, `retX`),
i.e. its only ABI return is the sret parameter itself. A caller does not read that return
(`gen_call_rets` skips the `StructReturn` return, `machinst/abi.rs:1991`): a call defines the
declared returns only (`gen_call_output`, `tryRegsOf`). -/
def sigRets (s : Clif.Signature) : List Clif.AbiParam :=
  match s.params.find? (·.purpose == .sret) with
  | some p => if s.returns.isEmpty then [p] else s.returns
  | none => s.returns

/-- The register class of an ABI return (`sigRets`): `tyClass` of its type; the struct pointer
an `sret` signature returns is a pointer (Cranelift's verifier: the `sret` parameter has the
pointer type), in an X register. -/
def retClass (p : Clif.AbiParam) : RegClass :=
  if p.purpose == .sret then .int else tyClass p.ty

/-- **The AAPCS64 return registers of a signature** (`compute_arg_locs` on `sigRets`): integer
returns in x0..x7, `f32`/`f64` ones in v0..v7 (`retRegsC` of their `retClass`). `lowerFunction`
only checks that it succeeds (at most 8 returns per class); the struct pointer of an `sret`
signature is returned in x8 (`retX`, `retRegsK`), not in the x0 this counts it in. -/
def abiRetRegs (s : Clif.Signature) : Option (List Reg) :=
  retRegsC ((sigRets s).map retClass) 0 0

/-- The signatures the end-to-end theorem covers (`E2E.InSubset.abiSigs`): `normal`
parameters and returns, plus at most one `sret` parameter (an `i64`, in x8), and then no
return values (Cranelift rejects `sret` with returns; the only ABI return is the struct
pointer, returned in x8, `sigRets`, `retX`). -/
def sigAbiOk (s : Clif.Signature) : Bool :=
  s.params.all (fun p => p.purpose == .normal || (p.purpose == .sret && p.ty == .i64)) &&
    s.returns.all (·.purpose == .normal) &&
    (s.params.filter (·.purpose == .sret)).length ≤ 1 &&
    (!s.params.any (·.purpose == .sret) || s.returns.isEmpty)

/-- Does `f` have a `tls_value` (Cranelift's `elf_gd` TLSDESC sequence)? -/
def hasTls (f : Clif.Function) : Bool :=
  f.blocks.any fun b => b.body.any fun st => match st.inst with
    | .tlsValue .. => true
    | _ => false

/-- The call-site signatures of `f`'s indirect calls (`call_indirect sigN`, and the exception
table's signature of a `try_call_indirect`), from `f`'s signature declarations. -/
def indSigs (f : Clif.Function) : List Clif.Signature :=
  f.blocks.flatMap fun b =>
    (b.body.filterMap fun st => match st.inst with
      | .callIndirect sig _ _ => f.sigDecls.lookup sig
      | _ => none) ++
    match b.term with
    | .tryCallIndirect _ _ et => (f.sigDecls.lookup et.sig).toList
    | _ => []

/-- The indirect calls of `f` pass their arguments in registers under a signature the
end-to-end theorem covers (`E2E.InSubset.indSigs`): at most 8 parameters, `sigAbiOk`. -/
def indSigsOk (f : Clif.Function) : Bool :=
  (indSigs f).all fun s => s.params.length ≤ 8 && sigAbiOk s

/-- The X-register number of each parameter of a signature whose parameters are all passed in
registers (`sigArgLocs` with at most 8 non-`sret` parameters): an `sret` parameter in x8, the
others in x0, x1, … in order (the `sret` parameter does not take a slot of that sequence).
`abiArgIdx ps k`: the numbering of `ps` when the next non-`sret` parameter goes in `x k`. -/
def abiArgIdx : List Clif.AbiParam → Nat → List Nat
  | [], _ => []
  | p :: ps, k => if p.purpose == .sret then 8 :: abiArgIdx ps k else k :: abiArgIdx ps (k + 1)

/-- The X register of parameter `i` of `s` (`abiArgIdx`; `i` itself past the end, so for a
signature without `sret` parameter it is `i`). -/
def argIdx (s : Clif.Signature) (i : Nat) : Nat := (abiArgIdx s.params 0).getD i i

/-- The value `lowerFunction` appends to every `return` of `f` (Cranelift's legalizer): for an
`sret` signature without return values (`sigRets`: its only ABI return is the struct pointer),
the entry block's `sret` parameter; empty for every other function. -/
def sretRet (f : Clif.Function) : List Clif.ValueId :=
  if sigRets f.sig != f.sig.returns then
    match f.blocks.head?, f.sig.params.findIdx? (·.purpose == .sret) with
    | some b0, some i => (b0.params[i]?.map (·.1)).toList
    | _, _ => []
  else []

/-- The terminator `lowerFunction` lowers for `t`: a `return` also returns `sretRet f`. -/
def abiTerm (f : Clif.Function) : Clif.Terminator → Clif.Terminator
  | .ret vs => .ret (vs ++ sretRet f)
  | t => t

/-- Byte sizes of the parameters of a signature (`sigArgs`: integer `normal`/`vmctx`
parameters up to 64 bits, `f32`/`f64`, an `i64` `sret` pointer). -/
def sigParamBytes (s : Clif.Signature) : Except String (List Nat) := sigArgs s

/-- `exception_payload_regs` (`isa/aarch64/abi.rs`): x0 and x1 for `system_v` (the default),
`tail`, `preserve_all` and `apple_aarch64` callees, none for the others. -/
def payloadRegs (c : Option Clif.CallConv) : List Reg :=
  match c with
  | none | some .systemV | some .tail | some .preserveAll | some .appleAarch64 => [.x 0, .x 1]
  | _ => []

/-- `try_call_info` (`machinst/isle.rs`): one landing-pad label per `tag`/`default` item (in
item order), then the continuation (the last label). `clobberAll` is
`get_regs_clobbered_by_call(callee, true) = ALL_CLOBBERS` (`tail`/`preserve_all` callees);
`rets` the number of declared returns, the results `gen_try_call_rets` puts first (an `sret`
callee's struct pointer is not one: `gen_call_rets` skips the `StructReturn` return). -/
def tryInfoOf (sig : Clif.Signature) (items : List (Option Nat)) (ls : List Label) :
    Option TryInfo :=
  if ls.length != items.length + 1 then none
  else some {
    continuation := ls.getLastD 0
    handlers := (items.zip ls).map fun | (some n, l) => .tag n l | (none, l) => .default l
    clobberAll := sig.callConv == some .tail || sig.callConv == some .preserveAll
    rets := sig.returns.length }

/-- The `ExceptionTable` operand of a `try_call`: its signature and item kinds. Callee
conventions other than `system_v` are rejected (Cranelift 0.136.1 panics on a `fast` one;
`tail`/`preserve_all` callees are not lowered by this backend), and so are `context` items
(Wasmtime's dynamic contexts; cg_clif never emits them). -/
def exnTableOpnd (f : Clif.Function) (et : Clif.ExnTable) :
    Except String (Clif.Signature × List (Option Nat)) := do
  let some sig := f.sigDecls.lookup et.sig | throw s!"try_call of undeclared sig{et.sig}"
  if !(sig.callConv.isNone || sig.callConv == some .systemV) then
    throw s!"try_call with calling convention {repr sig.callConv}"
  if !sigIntB sig then throw "try_call with f32/f64 parameters or returns"
  let items ← et.items.mapM fun
    | .tag n _ => pure (some n)
    | .default _ => pure none
    | .context _ => throw "exception table context items are not supported"
  pure (sig, items)

/-- The `InstructionData` of a `try_call`/`try_call_indirect` terminator. -/
def tryCallData (f : Clif.Function) : Clif.Terminator → Except String V
  | .tryCall fn args et => do
    let (sig, items) ← exnTableOpnd f et
    let some ext := f.extern? fn | throw s!"unknown fn{fn}"
    if ext.sig != sig then throw s!"try_call: sig{et.sig} is not the signature of fn{fn}"
    pure (instDataV "TryCall"
      [opcodeV "TryCall", .values args, .op (.funcRef fn), .op (.exnTable sig items)])
  | .tryCallIndirect callee args et => do
    let (sig, items) ← exnTableOpnd f et
    pure (instDataV "TryCallIndirect"
      [opcodeV "TryCallIndirect", .values (callee :: args), .op (.exnTable sig items)])
  | _ => throw "not a try_call"

/-- The vregs of a `try_call`'s return values and exception payloads (`lower.rs`
`try_call_rets`/`try_call_payloads`), allocated from `st`: one fresh vreg per declared return
(the return registers `retRegs`: `exnTableOpnd` admits integer signatures only, `sigIntB`; an
`sret` callee's struct pointer has none, as in `Lower::new`), then per payload register
(`payloadRegs`) the vreg of the return in that register (`set_vreg_alias`), else a fresh one.
`none`: more than 8 return values. -/
def tryRegsOf (sig : Clif.Signature) (st : LState) : Option ((List Reg × List Reg) × LState) := do
  let ps ← retRegs sig.returns.length
  let (rets, st) := ps.foldl (init := ((#[] : Array Reg), st)) fun (acc, st) _ =>
    let (r, st') := st.fresh .int
    (acc.push r, st')
  let (pays, st) := (payloadRegs sig.callConv).foldl (init := ((#[] : Array Reg), st))
    fun (acc, st) p => match ps.idxOf? p with
      | some i => (acc.push rets[i]!, st)
      | none =>
        let (r, st') := st.fresh .int
        (acc.push r, st')
  pure ((rets.toList, pays.toList), st)

/-- **The `ExceptionTable` operand of a typed `try_call`** (S11e6): `exnTableOpnd` without the
integer restriction `sigIntB` (the callee's parameters and returns may be `f32`/`f64`). -/
def exnTableOpndC (f : Clif.Function) (et : Clif.ExnTable) :
    Except String (Clif.Signature × List (Option Nat)) := do
  let some sig := f.sigDecls.lookup et.sig | throw s!"try_call of undeclared sig{et.sig}"
  if !(sig.callConv.isNone || sig.callConv == some .systemV) then
    throw s!"try_call with calling convention {repr sig.callConv}"
  let items ← et.items.mapM fun
    | .tag n _ => pure (some n)
    | .default _ => pure none
    | .context _ => throw "exception table context items are not supported"
  pure (sig, items)

/-- **The `InstructionData` of a typed `try_call`** (S11e6): a direct `try_call`'s callee may
take and return `f32`/`f64` (`exnTableOpndC`); a `try_call_indirect` is `tryCallData`'s
(integer signatures, `sigIntB`). -/
def tryCallDataC (f : Clif.Function) : Clif.Terminator → Except String V
  | .tryCall fn args et => do
    let (sig, items) ← exnTableOpndC f et
    let some ext := f.extern? fn | throw s!"unknown fn{fn}"
    if ext.sig != sig then throw s!"try_call: sig{et.sig} is not the signature of fn{fn}"
    pure (instDataV "TryCall"
      [opcodeV "TryCall", .values args, .op (.funcRef fn), .op (.exnTable sig items)])
  | t => tryCallData f t

/-- **The `InstructionData` of a typed `try_call`/`try_call_indirect`** (#419 slice 3):
`tryCallDataC`, and a `try_call_indirect`'s signature may take and return `f32`/`f64` too
(`exnTableOpndC`; the arguments are passed in their values' classes, the returns in
`tryRegsOfC`'s vregs: Cranelift's rule for `try_call_indirect` with the typed
`gen_call_args`/`gen_try_call_rets`). `lowerFunction` uses it through `tryCallDataL`;
`tryCallDataC` is unchanged (the validators `lowerCheckTC`/`lowerCheckTCF` keep it). -/
def tryCallDataCI (f : Clif.Function) : Clif.Terminator → Except String V
  | .tryCallIndirect callee args et => do
    let (sig, items) ← exnTableOpndC f et
    pure (instDataV "TryCallIndirect"
      [opcodeV "TryCallIndirect", .values (callee :: args), .op (.exnTable sig items)])
  | t => tryCallDataC f t

/-- **The vregs of a typed `try_call`** (S11e6; `lower.rs` `try_call_rets`/`try_call_payloads`):
one fresh vreg per declared return of the return's class (`retClass`, `vregs.alloc(ty)`; an
`sret` callee's struct pointer has none, as in `Lower::new`, #587), in the return registers of
their classes (`retRegsC`: x0.. / v0.., at most 8 of each), then per payload register
(`payloadRegs`: x0, x1) the vreg of the return in that register, else a fresh integer one. On
integer signatures it is `tryRegsOf`. -/
def tryRegsOfC (sig : Clif.Signature) (st : LState) : Option ((List Reg × List Reg) × LState) := do
  let ps ← retRegsC (sig.returns.map retClass) 0 0
  let (rets, st) := sig.returns.foldl (init := ((#[] : Array Reg), st)) fun (acc, st) q =>
    let (r, st') := st.fresh (retClass q)
    (acc.push r, st')
  let (pays, st) := (payloadRegs sig.callConv).foldl (init := ((#[] : Array Reg), st))
    fun (acc, st) p => match ps.idxOf? p with
      | some i => (acc.push rets[i]!, st)
      | none =>
        let (r, st') := st.fresh .int
        (acc.push r, st')
  pure ((rets.toList, pays.toList), st)

/-- The branch argument of the edge block of a `try_call`'s normal return (`rets`: the return
value vregs): a value's register, or a return value's vreg; renamed by `R` (the alias
resolution). An exception payload never occurs on the normal edge (`lowerFunction` rejects
it). -/
def normArgReg (R : Reg → Reg) (rets : List Reg) : Clif.TryArg → Reg
  | .val v => R (.vreg v .int)
  | .ret i => R (rets.getD i .xzr)
  | .exn _ => .xzr

/-- `lowerFunction`'s replacement of the call a `try_call` rule emits last by the `tryCall`
terminator with `try_call_info` `info`. -/
def tryFix (info : TryInfo) (ms : List MInst) : List MInst :=
  match ms.getLast? with
  | some (.call c) => ms.dropLast ++ [.tryCall c info]
  | _ => ms

def storeOpOfBytes : Nat → StoreOp
  | 1 => .store8 | 2 => .store16 | 4 => .store32 | _ => .store64

def loadOpOfBytes : Nat → LoadOp
  | 1 => .uload8 | 2 => .uload16 | 4 => .uload32 | _ => .uload64

/-- `MemFlagsData::trusted()`: `notrap aligned`. -/
def trustedFlags : Clif.MemFlags := { trapCode := none, aligned := true }

/-- The load of a stack-passed value of `bytes` bytes into `r`: an integer `ldr`/`ldrb`/`ldrh`
for an integer register, `ldr s`/`ldr d` for a float one. -/
def stackArgLoad (r : Reg) (bytes : Nat) (am : AMode) : MInst :=
  match r.homeCls with
  | .float => .fpuLoad (if bytes == 4 then .size32 else .size64) r am trustedFlags
  | .int => .load (loadOpOfBytes bytes) r am trustedFlags

/-- The store of a stack-passed value of `bytes` bytes from `r` (`stackArgLoad`'s inverse). -/
def stackArgStore (r : Reg) (bytes : Nat) (am : AMode) : MInst :=
  match r.homeCls with
  | .float => .fpuStore (if bytes == 4 then .size32 else .size64) r am trustedFlags
  | .int => .store (storeOpOfBytes bytes) r am trustedFlags

/-- The register classes of returned values (one register each): the class of the first
register of each (`int` for an empty list), as `retRegsC` places them. -/
def regsClasses (rss : List (List Reg)) : List RegClass :=
  rss.map fun rs => (rs.head?.map Reg.homeCls).getD .int

/-! ## Extern helpers -/

section Helpers
variable (ctx : Ctx)

def Ctx.valueType? (v : Nat) : Option CTy := (ctx.valTy[v]?).join
def Ctx.defInst? (v : Nat) : Option Nat := (ctx.valDef[v]?).join
def Ctx.defClif? (v : Nat) : Option Clif.Inst := do
  let i ← ctx.defInst? v
  (← ctx.insts[i]?).clif
def Ctx.valueReg? (v : Nat) : Option Reg := (ctx.valReg[v]?).join

end Helpers

/-- A `try_call_indirect` one of whose arguments has a float class in `ctx` (`valClassOf`). -/
def floatTryArgs (ctx : Ctx) : Clif.Terminator → Bool
  | .tryCallIndirect _ args _ =>
    args.any fun x => ((ctx.valueType? x).map CTy.valClass).getD .int == .float
  | _ => false

/-- **The data `lowerFunction` gives a `try_call`/`try_call_indirect`** (#419 slice 3): the typed
data `tryCallDataCI` for a `try_call_indirect` with a float argument (`floatTryArgs`) in a
function with an extern of a non-integer signature, else `tryCallDataC`. The guard keeps
`lowerFunction` unchanged where the earlier theorems describe it: on the functions whose
`try_call_indirect` arguments are integer positions (`Compile.functionE`, `functionET`,
`functionETC`, `functionETCF`, an integer context) and on the functions with integer externs
(`LowerLoopSimT.loop_runT`'s domain, whose recorded lowering is integer). -/
def tryCallDataL (f : Clif.Function) (ctx : Ctx) (t : Clif.Terminator) : Except String V :=
  if floatTryArgs ctx t && !(f.externs.all (sigIntB ·.2.sig)) then tryCallDataCI f t
  else tryCallDataC f t

/-- Keep an ISLE integer literal in the range of its ISLE type. -/
def normInt (ty : TypeId) (i : Int) : Int :=
  match (program.type? ty).map (·.kind) with
  | some (Isle.TypeKind.int t) =>
    let (w, signed) : Nat × Bool := match t with
      | .u8 => (8, false) | .u16 => (16, false) | .u32 => (32, false) | .u64 => (64, false)
      | .u128 => (128, false) | .usize => (64, false) | .i8 => (8, true) | .i16 => (16, true)
      | .i32 => (32, true) | .i64 => (64, true) | .i128 => (128, true) | .isize => (64, true)
    let m := i % (2 ^ w : Int)
    if signed && m ≥ (2 ^ (w - 1) : Int) then m - 2 ^ w else m
  | _ => i

/-- Sign-extend the low `bits` bits of `i` (`sign_extend_from_width`). -/
def sextFrom (bits : Nat) (i : Int) : Int :=
  if bits = 0 then i else
  let m := i % (2 ^ bits : Int)
  if m ≥ (2 ^ (bits - 1) : Int) then m - 2 ^ bits else m

/-- `u64` view of an `i64`/`Imm64`. -/
def u64 (i : Int) : Nat := (i % (2 ^ 64 : Int)).toNat

/-- Extern `Type → Option Type` predicates of `isle_prelude.rs` / `aarch64/lower/isle.rs`, by
term id (no dynamic vectors exist here: `is_dynamic_vector` is false). -/
def tyPred : TermId → Option (CTy → Bool)
  | TId.fits_in_16 => some fun t => t.bits ≤ 16
  | TId.fits_in_32 => some fun t => t.bits ≤ 32
  | TId.fits_in_64 => some fun t => t.bits ≤ 64
  | TId.ty_int_ref_scalar_64 | TId.ty_int_ref_scalar_64_extract =>
    some fun t => t.bits ≤ 64 && !t.isFloat && !t.isVector
  | TId.ty_32_or_64 => some fun t => t.bits == 32 || t.bits == 64
  | TId.ty_8_or_16 => some fun t => t.bits == 8 || t.bits == 16
  | TId.ty_16_or_32 => some fun t => t.bits == 16 || t.bits == 32
  | TId.ty_16 => some fun t => t.bits == 16
  | TId.ty_32 => some fun t => t.bits == 32
  | TId.ty_64 => some fun t => t.bits == 64
  | TId.ty_128 => some fun t => t.bits == 128
  | TId.ty_int => some CTy.isInt
  | TId.ty_scalar => some fun t => t.laneCount == 1
  | TId.ty_scalar_float => some CTy.isFloat
  | TId.ty_float_or_vec => some fun t => t.isFloat || t.isVector
  | TId.ty_vector_float => some fun t => match t with | .vec _ _ f => f | _ => false
  | TId.ty_vector_not_float => some fun t => match t with | .vec _ _ f => !f | _ => false
  | TId.ty_vec64 => some fun t => t.isVector && t.bits == 64
  | TId.ty_vec128 => some fun t => t.isVector && t.bits == 128
  | TId.ty_vec64_int => some fun t => match t with | .vec _ _ f => !f && t.bits == 64 | _ => false
  | TId.ty_vec128_int => some fun t => match t with | .vec _ _ f => !f && t.bits == 128 | _ => false
  | TId.ty_dyn_vec64 | TId.ty_dyn_vec128 | TId.ty_dyn64_int | TId.ty_dyn128_int => some fun _ => false
  | TId.lane_fits_in_32 => some fun t => t.isVector && t.laneBits ≤ 32
  | TId.int_fits_in_32 => some fun t => t == .int 8 || t == .int 16 || t == .int 32
  | TId.ty_int_ref_64 => some fun t => t == .int 64
  | TId.ty_int_ref_16_to_64 => some fun t => t == .int 16 || t == .int 32 || t == .int 64
  | TId.integral_ty | TId.valid_atomic_transaction =>
    some fun t => t == .int 8 || t == .int 16 || t == .int 32 || t == .int 64
  | _ => none

/-- The variant index of an `IntCC` value. -/
def V.intcc? : V → Option Nat := V.enum? tyIntCC some

open Isle (ExtResult) in
/-- Extern extractors: the input value to the term's argument values. Dispatch is on the term
id (`Isle.Aarch64.TId.*`, generated), a `Nat`-literal match. -/
def externExtract (ctx : Ctx) (t : Term) (v : V) (_st : LState) : ExtResult (List V) :=
  match tyPred t.id, v with
  | some p, .ty ty => if p ty then .ok [.ty ty] else .fail
  | some _, _ => .unmodeled s!"{t.name} on a non-type"
  | none, _ =>
  match t.id, v with
  -- Offset32 is represented by its signed raw integer, like the two conversions.
  -- The stock infallible extractor returns that raw i32 (isle_prelude.rs).
  | TId.offset32, .int i => .ok [.int i]
  | TId.def_inst, .value n => match ctx.defInst? n with
    | some i => .ok [.inst i]
    | none => .fail
  | TId.value_type, .value n => match ctx.valueType? n with
    | some ty => .ok [.ty ty]
    | none => .unmodeled s!"value_type of unknown v{n}"
  | TId.inst_data_value, .inst i => match ctx.insts[i]? with
    | some info => .ok [.ty (info.resTys.head?.getD .invalid), info.data]
    | none => .unmodeled s!"inst {i}"
  | TId.first_result, .inst i => match ctx.insts[i]? with
    | some info => match info.results.head? with
      | some r => .ok [.value r]
      | none => .fail
    | none => .unmodeled s!"inst {i}"
  | TId.is_second_result, .value n => match ctx.defInst? n >>= (ctx.insts[·]?) with
    | some info => if info.results[1]? == some n then .ok [.value n] else .fail
    | none => .fail
  | TId.i64_from_iconst, .value n => match ctx.defClif? n with
    | some (.iconst ty imm) => .ok [.int (sextFrom ty.width (imm64OfIconst ty imm))]
    | _ => .fail
  | TId.maybe_uextend, .value n => match ctx.defClif? n with
    | some (.extend .uextend _ x) => .ok [.value x]
    | _ => .ok [.value n]
  | TId.extended_value_from_value, .value n => match ctx.defClif? n with
    | some (.extend op _ x) =>
      match ctx.valueType? x with
      | some (.int b) =>
        let e : Option ExtendOp := match op, b with
          | .sextend, 8 => some .sxtb | .uextend, 8 => some .uxtb
          | .sextend, 16 => some .sxth | .uextend, 16 => some .uxth
          | .sextend, 32 => some .sxtw | .uextend, 32 => some .uxtw
          | _, _ => none
        match e with
        | some e => .ok [.op (.extended x e)]
        | none => .unmodeled "get_as_extended_value: bad width"
      | _ => .unmodeled "get_as_extended_value: operand type"
    | _ => .fail
  | TId.little_or_native_endian, .op (.memFlags f) =>
    if f.endianness == some .big then .fail else .ok [.op (.memFlags f)]
  | TId.u64_from_imm64, .int i => .ok [.int (u64 i)]
  | TId.nonzero_u64_from_imm64, .int i => if i == 0 then .fail else .ok [.int (u64 i)]
  | TId.imm12_from_u64, .int i => match Imm12.ofNat? (u64 i) with
    | some imm => .ok [.op (.imm12 imm)]
    | none => .fail
  | TId.i32_from_i64, .int i => if -(2 ^ 31 : Int) ≤ i ∧ i < 2 ^ 31 then .ok [.int i] else .fail
  | TId.u8_from_u64, .int i => if 0 ≤ i ∧ i < 256 then .ok [.int i] else .fail
  | TId.single_target, .labels [l] => .ok [.label l]
  | TId.single_target, .labels _ => .fail
  | TId.two_targets, .labels [a, b] => .ok [.label a, .label b]
  | TId.two_targets, .labels _ => .fail
  | TId.jump_table_targets, .labels (d :: ts) => .ok [.label d, .labels ts]
  | TId.jump_table_targets, .labels [] => .fail
  | TId.value_list_slice, .values vs => .ok [.values vs]
  | TId.value_slice_unwrap, .values (x :: xs) => .ok [.value x, .values xs]
  | TId.value_slice_unwrap, .values [] => .fail
  | TId.value_array_2, .values [a, b] => .ok [.value a, .value b]
  -- `unpack_value_array_3` (isle_prelude.rs:942)
  | TId.value_array_3, .values [a, b, c] => .ok [.value a, .value b, .value c]
  -- `symbol_value_data` (machinst/isle.rs:397, `Lower::symbol_value_data` lower.rs:1510):
  -- `Symbol { name, offset, colocated }` → `(name, Near iff colocated, offset)`, else `None`
  | TId.symbol_value_data, .op (.globalValue gv) => match ctx.func.globals.lookup gv with
    | some (.symbol name off colocated) =>
      .ok [.op (.extName name),
           .data tyRelocDistance (if colocated then VIdx.RelocDistance.Near else VIdx.RelocDistance.Far) [],
           .int off]
    | _ => .fail
  | TId.symbol_value_data, .op (.tlsGlobalValue gv) => match ctx.func.globals.lookup gv with
    | some (.tlsSymbol name off colocated) =>
      .ok [.op (.extName name),
           .data tyRelocDistance (if colocated then VIdx.RelocDistance.Near else VIdx.RelocDistance.Far) [],
           .int off]
    | _ => .fail
  | TId.block_array_2, .blockCalls [a, b] => .ok [.blockCalls [a], .blockCalls [b]]
  | TId.func_ref_data, .op (.funcRef fn) => match ctx.func.extern? fn with
    | some ext =>
      .ok [.op (.sig ext.sig), .op (.extName ext.name),
           .data tyRelocDistance (if ext.colocated then VIdx.RelocDistance.Near else VIdx.RelocDistance.Far) [],
           .bool false]
    | none => .unmodeled s!"fn{fn}"
  -- `lane_count() > 1` / `is_dynamic_vector()`
  | TId.multi_lane, .ty ty =>
    if ty.laneCount > 1 then .ok [.int ty.laneBits, .int ty.laneCount] else .fail
  | TId.dynamic_lane, .ty _ => .fail
  | TId.not_i64x2, .ty ty => if ty == .vec 64 2 false then .fail else .ok []
  -- aarch64 ISA flags: every extension is off by default (`has_lse`, `has_dotprod`, ...).
  | TId.use_lse, .inst _ | TId.use_dotprod, .inst _ | TId.use_i8mm, .inst _ => .fail
  | TId.sign_return_address_disabled, _ => .ok []
  -- shared flag `tls_model`: cg_clif sets `elf_gd` for ELF targets (`rustc_codegen_cranelift`
  -- `lib.rs`), as the backend fixes cg_clif's other flags (`is_pic`, `has_lse`, ...)
  | TId.tls_model, .ty _ => .ok [.data tyTlsModel VIdx.TlsModel.ElfGd []]
  -- `exception_sig` (machinst/isle.rs:387): the exception table's signature
  | TId.exception_sig, .op (.exnTable s _) => .ok [.op (.sig s)]
  -- S11e4 float constants. `u32_from_ieee32`/`u64_from_ieee64` (isle_prelude.rs:724-730,
  -- `Ieee32::bits`/`Ieee64::bits`): the literal's bit pattern, which `instData` stores as the
  -- `UnaryIeee32`/`UnaryIeee64` field.
  | TId.u32_from_ieee32, .int i => .ok [.int i]
  | TId.u64_from_ieee64, .int i => .ok [.int i]
  -- the generated fallible numeric extractors `u16_from_u32`/`u32_from_u64`
  -- (cranelift-codegen-meta gen_isle.rs:1167-1186: `x.try_into().ok()`)
  | TId.u16_from_u32, .int i => if 0 ≤ i ∧ i < 2 ^ 16 then .ok [.int i] else .fail
  | TId.u32_from_u64, .int i => if 0 ≤ i ∧ i < 2 ^ 32 then .ok [.int i] else .fail
  -- `u64_low32_bits_unset` (aarch64/lower/isle.rs:860-866): `val & 0xffffffff == 0`
  | TId.u64_low32_bits_unset, .int i => if u64 i % 2 ^ 32 = 0 then .ok [.int i] else .fail
  | _, v => .unmodeled s!"extractor {t.name} on {(repr v).pretty.take 60}"

/-- `ASIMDFPModImm::value16` (aarch64/inst/imms.rs:830-838): the 16-bit value of an 8-bit
encoding `0b_abcdefgh`, `0b_aBbb_cdef_gh00_0000`. -/
def fpImmValue16 (imm : Nat) : Nat :=
  let b05 := imm % 64
  let b6 := (imm / 64) % 2
  let b7 := (imm / 128) % 2
  b05 * 2 ^ 6 + (b6 * 3) * 2 ^ 12 + (1 - b6) * 2 ^ 14 + b7 * 2 ^ 15

/-- `ASIMDFPModImm::value32` (imms.rs:841-850): `0b_aBbb_bbbc_defg_h000 << 16`. -/
def fpImmValue32 (imm : Nat) : Nat :=
  let b05 := imm % 64
  let b6 := (imm / 64) % 2
  let b7 := (imm / 128) % 2
  b05 * 2 ^ 19 + (b6 * 31) * 2 ^ 25 + (1 - b6) * 2 ^ 30 + b7 * 2 ^ 31

/-- `ASIMDFPModImm::value64` (imms.rs:852-861): `0b_aBbb_bbbb_bbcd_efgh << 48`. -/
def fpImmValue64 (imm : Nat) : Nat :=
  let b05 := imm % 64
  let b6 := (imm / 64) % 2
  let b7 := (imm / 128) % 2
  b05 * 2 ^ 48 + (b6 * 255) * 2 ^ 54 + (1 - b6) * 2 ^ 62 + b7 * 2 ^ 63

/-- `ASIMDFPModImm::maybe_from_u64` (imms.rs:773-823): the candidate encoding gathers bits
`b0_5` (6 bits from the exponent's low end), `b6` and `b7` (the sign) of the value truncated to
the size; it is the immediate when its value is the value. Other sizes: `None`. -/
def fpModImm? (value : Nat) (s : ScalarSize) : Option ASIMDFPModImm :=
  match s with
  | .size16 =>
    let v := value % 2 ^ 16
    let imm := (v / 2 ^ 6) % 64 + ((v / 2 ^ 12) % 2) * 64 + ((v / 2 ^ 15) % 2) * 128
    if v == fpImmValue16 imm then some ⟨BitVec.ofNat 8 imm, s⟩ else none
  | .size32 =>
    let v := value % 2 ^ 32
    let imm := (v / 2 ^ 19) % 64 + ((v / 2 ^ 25) % 2) * 64 + ((v / 2 ^ 31) % 2) * 128
    if v == fpImmValue32 imm then some ⟨BitVec.ofNat 8 imm, s⟩ else none
  | .size64 =>
    let v := value % 2 ^ 64
    let imm := (v / 2 ^ 48) % 64 + ((v / 2 ^ 54) % 2) * 64 + ((v / 2 ^ 63) % 2) * 128
    if v == fpImmValue64 imm then some ⟨BitVec.ofNat 8 imm, s⟩ else none
  | _ => none

/-- `ASIMDMovModImm::zero` (imms.rs:748-756): immediate 0, no shift, the 64-bit form iff the
size is 64 bits. -/
def movModImmZero (s : ScalarSize) : ASIMDMovModImm := ⟨0#8, 0, s == .size64, false⟩

/-- `load_constant_full` (`aarch64/lower/isle.rs`): a `movz`/`movn` and `movk`s. -/
def loadConstantFull (bits : Nat) (signExt : Bool) (extendTo : OperandSize) (value : Nat)
    (st : LState) : Reg × LState :=
  let value := mask64 value
  let value :=
    match extendTo, signExt with
    | .size32, true => if bits < 32 then u64 (sextFrom bits value) % 2 ^ 32 else value
    | .size32, false => if bits < 32 then value % 2 ^ bits else value
    | .size64, true => if bits < 64 then u64 (sextFrom bits value) else value
    | .size64, false => if bits < 64 then value % 2 ^ bits else value
  let get (v : Nat) (sh : Nat) : Nat := (v / 2 ^ (sh * 16)) % 2 ^ 16
  let replace (old new sh : Nat) : Nat := old - get old sh * 2 ^ (sh * 16) + new * 2 ^ (sh * 16)
  let size : OperandSize := if value / 2 ^ 32 == 0 then .size32 else .size64
  let nslices := size.bits / 16
  let maxv := 2 ^ size.bits - 1
  let cand (op : MoveWideOp) (base : Nat) : Nat × MoveWideOp × Nat :=
    let first := ((List.range nslices).find? fun i => get (Nat.xor base value) i != 0).getD 0
    (replace base (get value first) first, op, first)
  let cz := cand .movZ 0
  let cn := cand .movN maxv
  let cnt (b : Nat) := ((List.range 4).filter fun i => get (Nat.xor b value) i != 0).length
  let (running, op, first) := if cnt cn.1 < cnt cz.1 then cn else cz
  let (rd, st) := st.fresh .int
  let imm : MoveWideConst :=
    ⟨match op with | .movZ => get value first | .movN => 2 ^ 16 - 1 - get value first, first⟩
  let st := st.emit (.movWide op rd imm size)
  let (rd, st, _) := (List.range nslices).foldl (init := (rd, st, running)) fun (rd, st, run) sh =>
    if sh ≤ first then (rd, st, run) else
    let b := get value sh
    if b != get run sh then
      let (rd', st) := st.fresh .int
      (rd', st.emit (.movK rd' rd ⟨b, sh⟩ size), replace run b sh)
    else (rd, st, run)
  (rd, st)

/-- `V` of a `ValueRegsVec` entry list. -/
def regsOf? : V → Option (List (List Reg))
  | .regsVec rss => some rss
  | _ => none

open Isle (ExtResult) in
/-- Extern constructors, dispatched on the term id (`Isle.Aarch64.TId.*`). -/
def externCtor (ctx : Ctx) (t : Term) (args : List V) (st : LState) (allowQMem : Bool := false) :
    ExtResult (V × LState) :=
  let ok (v : V) : ExtResult (V × LState) := .ok (v, st)
  let optOk (o : Option V) : ExtResult (V × LState) := match o with
    | some v => .ok (v, st)
    | none => .fail
  match tyPred t.id, args with
  | some p, [.ty ty] => if p ty then ok (.ty ty) else .fail
  | _, _ =>
  match t.id, args with
  -- prelude.isle / isle_prelude.rs
  | TId.i64_sextend_imm64, [.ty ty, .int x] => ok (.int (sextFrom ty.bits x))
  | TId.ty_bits, [.ty ty] => ok (.int ty.bits)
  | TId.ty_bytes, [.ty ty] => ok (.int ty.bytes)
  -- `ty_mask` (isle_prelude.rs:366): `2^bits - 1`
  | TId.ty_mask, [.ty ty] => ok (.int (2 ^ ty.bits - 1))
  | TId.offset32_to_i32, [.int i] => ok (.int i)
  | TId.i32_to_offset32, [.int i] => ok (.int i)
  | TId.signed_cond_code, [cc] => match cc.intcc? with
    | some n => if [VIdx.IntCC.SignedGreaterThanOrEqual, VIdx.IntCC.SignedGreaterThan,
        VIdx.IntCC.SignedLessThanOrEqual, VIdx.IntCC.SignedLessThan].contains n then ok cc else .fail
    | none => .unmodeled "signed_cond_code"
  | TId.unsigned_cond_code, [cc] => match cc.intcc? with
    | some n => if [VIdx.IntCC.Equal, VIdx.IntCC.UnsignedGreaterThanOrEqual,
        VIdx.IntCC.UnsignedGreaterThan, VIdx.IntCC.UnsignedLessThanOrEqual,
        VIdx.IntCC.UnsignedLessThan, VIdx.IntCC.NotEqual].contains n then ok cc else .fail
    | none => .unmodeled "unsigned_cond_code"
  | TId.trap_code_division_by_zero, [] => ok (.op (.trapCode .intDivz))
  | TId.trap_code_integer_overflow, [] => ok (.op (.trapCode .intOvf))
  | TId.safe_divisor_from_imm64, [.ty ty, .int v] =>
    let minusOne : Nat := 2 ^ (ty.bytes * 8) - 1
    let bits := u64 v % 2 ^ (ty.bytes * 8)
    if bits == 0 || bits == minusOne then .fail else ok (.int bits)
  -- prelude_lower.isle / machinst/isle.rs
  | TId.value_reg, [.reg r] => ok (.regs [r])
  | TId.value_regs, [.reg a, .reg b] => ok (.regs [a, b])
  | TId.output_none, [] => ok (.regsVec [])
  | TId.output, [.regs rs] => ok (.regsVec [rs])
  | TId.output_vec, [.regsVec rss] => ok (.regsVec rss)
  | TId.temp_writable_reg, [.ty ty] => match ty.regClass? with
    | some cls => let (r, st) := st.fresh cls; .ok (.reg r, st)
    | none => .unmodeled s!"temp_writable_reg of {repr ty}"
  | TId.opportunistic_def, [_, _] => ok (.op .unit)
  | TId.put_in_reg, [.value n] => match ctx.valueReg? n with
    | some r => ok (.reg r)
    | none => .unmodeled s!"put_in_reg v{n}"
  | TId.put_in_regs, [.value n] => match ctx.valueReg? n with
    | some r => ok (.regs [r])
    | none => .unmodeled s!"put_in_regs v{n}"
  | TId.put_in_regs_vec, [.values vs] => match vs.mapM ctx.valueReg? with
    | some rs => ok (.regsVec (rs.map fun r => [r]))
    | none => .unmodeled "put_in_regs_vec"
  | TId.value_regs_get, [.regs rs, .int i] => match rs[i.toNat]? with
    | some r => ok (.reg r)
    | none => .unmodeled "value_regs_get index"
  | TId.jump_table_size, [.labels ls] => ok (.int ls.length)
  | TId.writable_reg_to_reg, [r] => ok r
  -- `invalid_reg` (machinst/isle.rs:107): `Reg::invalid_sentinel()`
  | TId.invalid_reg, [] => ok (.reg Reg.invalid)
  | TId.is_sinkable_inst, [_] => .fail
  | TId.emit, [i] => match MInst.ofV i with
    | some m => .ok (.op .unit, st.emit m)
    | none => .unmodeled s!"emit of {((i.variant?).map (·.2.1)).getD "?"}"
  | TId.box_external_name, [n] => ok n
  | TId.abi_sig, [s] => ok s
  | TId.abi_stackslot_addr, [rd, .op (.stackSlot s), .int off] =>
    match ctx.slotOff.lookup s with
    | some base =>
      ok (.data tyMInst VIdx.MInst.LoadAddr [rd, .data tyAMode VIdx.AMode.SlotOffset [.int (base + off)]])
    | none => .unmodeled s!"stack slot ss{s}"
  | TId.abi_stackslot_offset_into_slot_region, [.op (.stackSlot s), .int a, .int b] =>
    match ctx.slotOff.lookup s with
    | some base => ok (.int (base + a + b))
    | none => .unmodeled s!"stack slot ss{s}"
  -- each returned value in the next return register of its class (`retRegsC`), and the ABI
  -- return `lowerFunction` appends for an `sret` function (`sretRet`: its struct pointer) in
  -- x8 (`retRegsK`, `retX`: `Lower::gen_return` returns `sret_reg` in the `StructReturn`
  -- return's location); at most 8 values in all (the backend's bound, as before the typed ABI)
  | TId.gen_return, [.regsVec rss] =>
    if rss.length ≤ 8 then
      match retRegsK (rss.length - (sretRet ctx.func).length) (regsClasses rss),
          rss.mapM (fun | [r] => some r | _ => none) with
      | some ps, some rs => .ok (.op .unit, st.emit (.rets (rs.zip ps)))
      | _, _ => .unmodeled "gen_return: multi-register values"
    else .unmodeled "gen_return: more than 8 return values"
  -- typed calls (S11e5a; Cranelift's `Lower::gen_call_output`, `machinst/lower.rs:630`): one
  -- fresh vreg per declared return, of the return's class (`vregs.alloc(ty)`, `rc_for_type`:
  -- `retClass`); an `sret` callee's struct pointer gets none (`gen_call_rets` skips the
  -- `StructReturn` return, `machinst/abi.rs:1991`: the call does not define x8 or x0)
  | TId.gen_call_output, [.op (.sig s)] =>
    let (rs, st) := s.returns.foldl (init := (#[], st)) fun (acc, st) p =>
      let (r, st) := st.fresh (retClass p)
      (acc.push [r], st)
    .ok (.regsVec rs.toList, st)
  -- `Callee::gen_call_args` (`machinst/abi.rs:1819`): each argument at its location of
  -- `compute_arg_locs` (`sigArgLocs`: x0..x7 / v0..v7 by the parameter's class, x8 for `sret`,
  -- then the stack); a register one becomes a fixed use (`process_arg_slot`), a stack one a
  -- store into the outgoing area (`gen_store_stack`, `stackArgStore`: `str`/`strb`/`strh` or
  -- `str s`/`str d` by the argument register's class, the parameter's for CLIF the verifier
  -- accepts)
  | TId.gen_call_args, [.op (.sig s), .regsVec rss] =>
    match sigArgLocsWithQMem allowQMem s, rss.mapM (fun | [r] => some r | _ => none) with
    | .ok (locs, _), some rs =>
      let bytes := match (if allowQMem then s.params.mapM nativeQArgBytes else sigArgs s) with
        | .ok b => b
        | _ => []
      let (uses, st) := ((locs.zip rs).zip bytes).foldl (init := (#[], st))
        fun (acc, st) ((loc, r), b) => match loc with
          | .reg p => (acc.push (r, p), st)
          | .stack off =>
            let am := AMode.spOffset off
            (acc, st.emit (if allowQMem && b == 16 then .store .fpuStore128 r am trustedFlags
              else stackArgStore r b am))
      .ok (.op (.callArgs uses.toList), st)
    | .error e, _ => .unmodeled s!"gen_call_args: {e}"
    | _, none => .unmodeled "gen_call_args: multi-register value"
  -- `Callee::gen_call_rets` (`machinst/abi.rs:1995`): each output in the return register of
  -- its class (`compute_arg_locs` on the returns, `retRegsC`; the outputs are
  -- `gen_call_output`'s, one per declared return, of its class); at most 8 values in all (the
  -- backend's bound, as `gen_return`)
  | TId.gen_call_rets, [.op (.sig _), .regsVec rss] =>
    if rss.length ≤ 8 then
      match retRegsC (regsClasses rss) 0 0, rss.mapM (fun | [r] => some r | _ => none) with
      | some ps, some rs => ok (.op (.callRets (ps.zip rs)))
      | _, _ => .unmodeled "gen_call_rets: multi-register values"
    else .unmodeled "gen_call_rets: more than 8 return values"
  | TId.try_call_none, [] => ok (.op .tryCallNone)
  | TId.try_call_info, [.op (.exnTable s items), .labels ls] =>
    match tryInfoOf s items ls with
    | some ti => ok (.op (.tryCallInfo ti))
    | none => .unmodeled "try_call_info: label count"
  -- `gen_try_call_rets` (`Lower::gen_try_call_rets` → `gen_call_rets` with payloads): the
  -- return vregs in the return registers (the declared returns: an `sret` callee's struct
  -- pointer has no def), then each payload register that is not also a return register (a
  -- payload in a return register shares the return's vreg, as `set_vreg_alias` makes it
  -- there); the return registers of the returns' classes (`retRegsC`, typed `try_call`,
  -- S11e6: x0.. / v0..)
  | TId.gen_try_call_rets, [.op (.sig s)] =>
    let (rets, pays) := ctx.tryRegs
    match retRegsC (s.returns.map retClass) 0 0 with
    | some ps =>
      if ps.length != rets.length then .unmodeled "gen_try_call_rets: return count"
      else
        let extra := ((payloadRegs s.callConv).zip pays).filter fun (p, _) => !ps.contains p
        ok (.op (.callRets (ps.zip rets ++ extra)))
    | none => .unmodeled "gen_try_call_rets: more than 8 return values"
  | TId.gen_call_info, [.op (.sig s), .op (.extName n), .op (.callArgs us), .op (.callRets ds), _, _] =>
    match sigArgLocsWithQMem allowQMem s with
    | .ok (_, stack) =>
      .ok (.op (.callInfo ⟨.sym n, us, ds⟩), { st with outgoing := max st.outgoing stack })
    | .error e => .unmodeled s!"gen_call_info: {e}"
  | TId.gen_call_ind_info, [.op (.sig s), .reg r, .op (.callArgs us), .op (.callRets ds), _] =>
    match sigArgLocsWithQMem allowQMem s with
    | .ok (_, stack) =>
      .ok (.op (.callInfo ⟨.reg r, us, ds⟩), { st with outgoing := max st.outgoing stack })
    | .error e => .unmodeled s!"gen_call_ind_info: {e}"
  -- aarch64 inst.isle / lower.isle helpers (aarch64/lower/isle.rs)
  | TId.use_fp16, [] => ok (.bool false)
  | TId.is_pic, [] => ok (.bool true)
  -- S11e4 float constants: `asimd_mov_mod_imm_zero` (aarch64/lower/isle.rs:844-846,
  -- `ASIMDMovModImm::zero`) and `asimd_fp_mod_imm_from_u64` (isle.rs:856-858,
  -- `ASIMDFPModImm::maybe_from_u64`, a partial constructor). The literal pool of
  -- `constant_f64`'s last rule (`emit_u64_le_const`, `mem_flags_trusted_data`) is below (#565).
  | TId.asimd_mov_mod_imm_zero, [s] => match s.scalarSize? with
    | some sz => ok (.op (.movModImm (movModImmZero sz)))
    | none => .unmodeled "asimd_mov_mod_imm_zero"
  | TId.asimd_fp_mod_imm_from_u64, [.int v, s] => match s.scalarSize? with
    | some sz => optOk ((fpModImm? (u64 v) sz).map (.op ∘ .fpModImm))
    | none => .unmodeled "asimd_fp_mod_imm_from_u64"
  -- `fpu_op_ri_ushr`/`fpu_op_ri_sli` (aarch64/lower/isle.rs:777-803): `UShr32`/`Sli32` at 32 bits,
  -- `UShr64`/`Sli64` at 64, the immediate `FPURightShiftImm`/`FPULeftShiftImm::maybe_from_u8(
  -- shift, ty_bits)` (`FPUOpRI.toV`/`FPUOpRIMod.toV`); its `.unwrap()` on an out-of-range shift
  -- and the `unimplemented!` of another size panic (unmodeled)
  | TId.fpu_op_ri_ushr, [.int b, .int s] =>
    if ushrImmOk s b then ok (.data tyFPUOpRI (laneVariant b) [.int s, .int b])
    else .unmodeled "fpu_op_ri_ushr: size not 32/64 or shift out of range"
  | TId.fpu_op_ri_sli, [.int b, .int s] =>
    if sliImmOk s b then ok (.data tyFPUOpRIMod (laneVariant b) [.int s, .int b])
    else .unmodeled "fpu_op_ri_sli: size not 32/64 or shift out of range"
  | TId.move_wide_const_from_u64, [.ty ty, .int n] =>
    let n := if ty.bits < 64 then u64 n % 2 ^ ty.bits else u64 n
    optOk ((MoveWideConst.ofNat? n).map (.op ∘ .moveWideConst))
  | TId.move_wide_const_from_inverted_u64, [.ty ty, .int n] =>
    let n := 2 ^ 64 - 1 - u64 n
    let n := if ty.bits < 64 then n % 2 ^ ty.bits else n
    optOk ((MoveWideConst.ofNat? n).map (.op ∘ .moveWideConst))
  -- `emit_u64_le_const` (machinst/isle.rs:441): the constant pool's little-endian `u64` entry of
  -- `value`. Cranelift's `VCodeConstants` deduplicates `U64` entries by value
  -- (`VCodeConstants::insert`), so within a function the entry is identified by its value, which
  -- is the `VCodeConstant` the model uses (#565). The pool is emitted after the function body
  -- (`emitFunc`: the entries the literal loads use, in first-use order, as `MachBuffer` does).
  | TId.emit_u64_le_const, [.int n] => ok (.op (.vcodeConst (u64 n)))
  -- `mem_flags_trusted_data` (isle_prelude.rs: `MemFlagsData::trusted()`, `notrap aligned`): the
  -- flags of `constant_f64`'s literal-pool load (#565)
  | TId.mem_flags_trusted_data, [] => ok (.op (.memFlags trustedFlags))
  | TId.imm_logic_from_u64, [.ty ty, .int n] =>
    if ty == .int 32 || ty == .int 64 then
      optOk ((ImmLogic.ofNat? (u64 n) (.ofBits ty.bits)).map (.op ∘ .immLogic))
    else .fail
  | TId.imm_size_from_type, [.ty ty] =>
    if ty == .int 32 then ok (.int 32) else if ty == .int 64 then ok (.int 64) else .fail
  | TId.imm_logic_from_imm64, [.ty ty, .int n] =>
    let ty := if ty.bits < 32 then CTy.int 32 else ty
    if ty == .int 32 || ty == .int 64 then
      optOk ((ImmLogic.ofNat? (u64 n) (.ofBits ty.bits)).map (.op ∘ .immLogic))
    else .fail
  | TId.imm_shift_from_imm64, [.ty ty, .int n] =>
    let v := Nat.land (u64 n) (ty.bits - 1)
    if v < 64 then ok (.op (.immShift v)) else .fail
  | TId.imm_shift_from_u8, [.int n] => if n < 64 then ok (.op (.immShift n.toNat)) else .fail
  | TId.u8_into_uimm5, [.int n] => if n < 32 then ok (.op (.uimm5 n.toNat)) else .fail
  | TId.u8_into_imm12, [.int n] => optOk ((Imm12.ofNat? n.toNat).map (.op ∘ .imm12))
  | TId.u64_into_imm_logic, [.ty ty, .int n] =>
    if ty == .int 32 || ty == .int 64 then
      optOk ((ImmLogic.ofNat? (u64 n) (.ofBits ty.bits)).map (.op ∘ .immLogic))
    else .fail
  | TId.branch_target, [.label l] => ok (.label l)
  | TId.targets_jt_space, [.labels ls] => ok (.int (4 * (8 + ls.length)))
  | TId.lshl_from_imm64, [.ty ty, .int n] =>
    match shiftImm? (u64 n) with
    | some s => if ty.bits ≤ 255 then ok (.op (.shiftOpAndAmt ⟨.lsl, Nat.land s (ty.bits - 1)⟩))
      else .fail
    | none => .fail
  | TId.ashr_from_u64, [.ty ty, .int n] =>
    match shiftImm? n.toNat with
    | some s => if ty.bits ≤ 255 then ok (.op (.shiftOpAndAmt ⟨.asr, Nat.land s (ty.bits - 1)⟩))
      else .fail
    | none => .fail
  | TId.put_extended_in_reg, [.op (.extended x _)] => match ctx.valueReg? x with
    | some r => ok (.reg r)
    | none => .unmodeled "put_extended_in_reg"
  | TId.get_extended_op, [.op (.extended _ e)] => ok (.data tyExtendOp e.idx [])
  | TId.nzcv, [.bool n, .bool z, .bool c, .bool v] => ok (.op (.nzcv ⟨n, z, c, v⟩))
  | TId.cond_br_zero, [r, s] => ok (.data tyCondBrKind VIdx.CondBrKind.Zero [r, s])
  | TId.cond_br_not_zero, [r, s] => ok (.data tyCondBrKind VIdx.CondBrKind.NotZero [r, s])
  | TId.cond_br_cond, [c] => ok (.data tyCondBrKind VIdx.CondBrKind.Cond [c])
  | TId.zero_reg, [] => ok (.reg .xzr)
  | TId.writable_zero_reg, [] => ok (.reg .xzr)
  | TId.a64_extr_imm, [.ty ty, .op (.immShift s)] =>
    if ty == .int 32 then ok (.op (.shiftOpAndAmt ⟨.lsl, s⟩))
    else if ty == .int 64 then ok (.op (.shiftOpAndAmt ⟨.lsr, s⟩))
    else .fail
  | TId.load_constant_full, [.ty ty, ext, sz, .int v] =>
    match ext.enumOf? tyImmExtend, sz.size? with
    | some (e, _), some size =>
      let (r, st) := loadConstantFull ty.bits (e == VIdx.ImmExtend.Sign) size (u64 v) st
      .ok (.reg r, st)
    | _, _ => .unmodeled "load_constant_full"
  | TId.uimm12_scaled_from_i64, [.int v, .ty ty] =>
    optOk ((uimm12Scaled? v ty.bytes).map (.op ∘ .uimm12Scaled))
  | TId.uimm12_scaled_nonzero_from_i64, [.int v, .ty ty] =>
    if v == 0 then .fail else optOk ((uimm12Scaled? v ty.bytes).map (.op ∘ .uimm12Scaled))
  | TId.simm9_from_i64, [.int v] => optOk ((simm9? v).map (.op ∘ .simm9))
  | TId.cond_code, [cc] => match cc.intcc? >>= condOfIntCC with
    | some c => ok (.data tyCond c.idx [])
    | none => .unmodeled "cond_code"
  | TId.invert_cond, [c] => match c.cond? with
    | some c => ok (.data tyCond c.invert.idx [])
    | none => .unmodeled "invert_cond"
  | TId.shift_masked_imm, [.ty ty, .int n] => ok (.int (Nat.land (u64 n % 256) (ty.laneBits - 1)))
  | TId.shift_mask, [.ty ty] => optOk ((ImmLogic.ofNat? (ty.laneBits - 1) .size32).map (.op ∘ .immLogic))
  | TId.bfm_immr, [.ty ty, .int a, .int b] =>
    let w := ty.laneBits
    let a := Nat.land (u64 a % 256) (w - 1)
    let b := Nat.land (u64 b % 256) (w - 1)
    ok (.op (.uimm6 (if a ≤ b then b - a else w - (a - b))))
  | TId.bfm_imms, [.ty ty, .int a, .int _] =>
    let w := ty.laneBits
    let a := Nat.land (u64 a % 256) (w - 1)
    ok (.op (.uimm6 (w - 1 - a)))
  | TId.negate_imm_shift, [.ty ty, .op (.immShift s)] =>
    let size := ty.bits
    ok (.op (.immShift (Nat.land ((size + 256 - s) % 256) (size - 1))))
  | TId.rotr_mask, [.ty ty] => optOk ((ImmLogic.ofNat? (ty.bits - 1) .size32).map (.op ∘ .immLogic))
  | TId.rotr_opposite_amount, [.ty ty, .op (.immShift s)] =>
    let amount := Nat.land s (ty.bits - 1)
    let r := ty.bits - amount
    if r < 64 then ok (.op (.immShift r)) else .fail
  | TId.test_and_compare_bit_const, [.ty ty, .int n] =>
    let n := u64 n
    let ones := (List.range 64).filter (n.testBit ·)
    match ones with
    | [bit] => if bit < ty.bits then ok (.int bit) else .fail
    | _ => .fail
  -- numerics.isle (generated `isle_numerics.rs`)
  | TId.i32_checked_add, [.int a, .int b] =>
    let s := a + b
    if -(2 ^ 31 : Int) ≤ s ∧ s < 2 ^ 31 then ok (.int s) else .fail
  | TId.i64_checked_neg, [.int a] => if a == -(2 ^ 63 : Int) then .fail else ok (.int (-a))
  | TId.u64_eq, [.int a, .int b] => ok (.bool (a == b))
  | TId.u64_gt, [.int a, .int b] => ok (.bool (a > b))
  | TId.u64_wrapping_add, [.int a, .int b] => ok (.int (u64 (a + b)))
  | TId.u64_wrapping_sub, [.int a, .int b] => ok (.int (u64 (a - b)))
  | TId.u64_wrapping_shl, [.int a, .int b] => ok (.int (u64 (a * 2 ^ (b.toNat % 64))))
  | TId.u64_is_odd, [.int a] => ok (.bool (a % 2 == 1))
  | TId.u8_into_u32, [.int a] | TId.u8_into_u64, [.int a] | TId.u16_into_u64, [.int a]
  | TId.i32_into_i64, [.int a] | TId.u32_into_u64, [.int a] => ok (.int a)
  | TId.i64_cast_unsigned, [.int a] => ok (.int (u64 a))
  -- clif_lower.isle
  | TId.value_array_2, [.value a, .value b] => ok (.values [a, b])
  -- `pack_value_array_3` (isle_prelude.rs:948)
  | TId.value_array_3, [.value a, .value b, .value c] => ok (.values [a, b, c])
  | TId.block_array_2, [.blockCalls a, .blockCalls b] => ok (.blockCalls (a ++ b))
  | _, args => .unmodeled s!"constructor {t.name} ({args.length} args)"

/-- The embedding: ISLE constants, data, and the extern helpers. -/
def sem (ctx : Ctx) (allowQMem : Bool := false) : Isle.Sem V LState where
  int ty i := .int (normInt ty i)
  bool b := .bool b
  prim ty n := if ty == TyId.Type then (CTy.ofName? n).map .ty else none
  eq a b := a == b
  mkData ty k fs := .data ty k fs
  unData ty v := match v with
    | .data t k fs => if t == ty then some (k, fs) else none
    | _ => none
  ctor t args st := externCtor ctx t args st allowQMem
  extract := externExtract ctx

/-! ## The lowering driver (`machinst/lower.rs`) -/

/-- A block of VCode. `params` are the block's parameter vregs (empty for the entry block,
whose parameters the `Args` pseudo-instruction and the stack-argument loads define);
`branchArgs` are the arguments of the block's terminating `jump` to its successor's
parameters (empty for every other terminator: branches with arguments to a target go
through an edge block). -/
structure VBlock where
  label : Label
  insts : Array MInst
  params : Array Reg := #[]
  branchArgs : Array Reg := #[]
  deriving Inhabited, Repr

/-- The selected code of one function, over virtual registers. -/
structure VCode where
  name : String
  blocks : Array VBlock
  /-- Class of every virtual register (index = vreg number). -/
  classes : Array RegClass
  /-- Size of the explicit stack-slot region. -/
  slotBytes : Nat
  outgoing : Nat
  /-- Rules fired, in firing order (Cranelift `trace-log` order). -/
  rulesFired : Array RuleId
  /-- Cranelift's effective coldness (`ir/function.rs` `is_effectively_cold`: a `cold` block or
  one ending in `trap`) of the blocks the lowering creates, by label; an edge block inherits it
  from its successor (`blockorder.rs:282-288`). `prepare`'s edge blocks are not listed:
  `coldOf` gives them their successor's. -/
  cold : Array Bool := #[]
  /-- The first label of the lowering's edge blocks (`lowerFunction`: the number of CLIF blocks;
  its edge blocks, a `jump` with the arguments of one `brif`/`br_table`/`try_call` successor,
  have the labels from it on); `none`: the lowering made no such blocks (`Stock.lower` leaves it
  `none`). `prepare` places the critical ones right after their source, as Cranelift places its
  critical-edge blocks (`blockorder.rs:204-233`). -/
  edgeFrom : Option Nat := none
  deriving Inhabited

/-- The effective coldness of block `vb` (`cold`; a block not listed: its `jump` target's). -/
def VCode.coldOf (vc : VCode) (vb : VBlock) : Bool :=
  match vc.cold[vb.label]? with
  | some c => c
  | none => match vb.insts.back? with
    | some (.jump t) => vc.cold[t]?.getD false
    | _ => false

/-- Does the VCode contain a `tryCall` (the call of a `try_call`)? -/
def VCode.hasTryCall (vc : VCode) : Bool :=
  vc.blocks.any fun vb => vb.insts.any fun i => i matches .tryCall ..

/-- Does the VCode contain an `ElfTlsGetAddr` (the TLSDESC sequence of a `tls_value`)? -/
def VCode.hasTls (vc : VCode) : Bool :=
  vc.blocks.any fun vb => vb.insts.any fun i => i matches .elfTlsGetAddr ..

/-- Stack-slot layout (`Callee::new`): slots in id order, each aligned to
`max(8, align)`. -/
def slotLayout (slots : List (Nat × Clif.StackSlot)) : List (Nat × Nat) × Nat :=
  let sorted := slots.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  let (offs, end_) := sorted.foldl (init := (#[], 0)) fun (acc, e) (id, s) =>
    let align := max 8 (s.align.getD 1)
    let start := alignTo e align
    (acc.push (id, start), start + s.size)
  (offs.toList, end_)

/-- Build the lowering context of a function: instruction table (statements, then the
terminator, block by block), value types/definitions, and one vreg per value, of the class of
its type (`CTy.regClass?`: `.int` for `i8..i64`, `.float` for `f32`/`f64`). -/
def buildCtx (f : Clif.Function) (allowQMem : Bool := false) :
    Except String (Ctx × Array (Nat × Nat) × LState) := do
  let accepts := if allowQMem then nativeQValTyOk else valTyOk
  let sigOf (r : Nat) : Option Clif.Signature := (f.extern? r).map (·.sig)
  -- value ids and types
  let mut maxV := 0
  for b in f.blocks do
    for (v, _) in b.params do maxV := max maxV (v + 1)
    for s in b.body do
      for r in s.results do maxV := max maxV (r + 1)
  let mut valTy : Array (Option CTy) := Array.replicate maxV none
  let mut valDef : Array (Option Nat) := Array.replicate maxV none
  let mut insts : Array IInfo := #[]
  -- (block index → range of instruction indices [start, end))
  let mut ranges : Array (Nat × Nat) := #[]
  for b in f.blocks do
    for (v, ty) in b.params do
      if !accepts ty then throw s!"block parameter v{v} is {ty.name}"
      valTy := valTy.set! v (some (CTy.ofClif ty))
    let start := insts.size
    for s in b.body do
      let data ← instData f s.inst (allowQMem := allowQMem)
      let some tys := s.inst.resultTypes sigOf (f.sigDecls.lookup ·) |
        throw "ill-typed instruction"
      if tys.length != s.results.length then throw "result count mismatch"
      for (r, ty) in s.results.zip tys do
        if !accepts ty then throw s!"value v{r} is {ty.name}"
        valTy := valTy.set! r (some (CTy.ofClif ty))
        valDef := valDef.set! r (some insts.size)
      insts := insts.push ⟨data, s.results, tys.map CTy.ofClif, some s.inst⟩
    -- terminator (data filled in by the driver; placeholder here)
    insts := insts.push ⟨.op .unit, [], [], none⟩
    ranges := ranges.push (start, insts.size)
  -- Addresses are `i64` on aarch64 (the Cranelift verifier rejects narrower pointers).
  for info in insts do
    let addr? : Option Nat := match info.clif with
      | some (.load _ _ _ p _) | some (.store _ _ _ _ p _) => some p
      | _ => none
    if let some p := addr? then
      if (valTy[p]?).join != some (.int 64) then
        throw s!"`{instText info.clif.get!}`: address v{p} is not i64 (pointer width 64)"
    if allowQMem then
      if let some (.bitcast (.vec _) _ x) := info.clif then
        match (valTy[x]?).join with
        | some (.vec lane lanes _) =>
          if lane * lanes != 128 then throw "native Q bitcast source is not 128 bits"
        | _ => throw "native Q bitcast source is not a vector"
  -- value registers: vreg n for value n, of the class of its type
  let valReg : Array (Option Reg) := (Array.range maxV).map fun v =>
    ((valTy[v]?).join).map fun t => .vreg v t.valClass
  let (slotOff, _) := slotLayout f.slots
  let ctx : Ctx := { func := f, insts, valTy, valDef, valReg, slotOff }
  let st : LState := { nextVreg := maxV,
                       classes := (Array.range maxV).map fun v => (((valTy[v]?).join).map CTy.valClass).getD .int }
  pure (ctx, ranges, st)

/-- Run the ISLE term `term` on `args`. -/
def runTerm (ctx : Ctx) (term : String) (args : List V) (st : LState) (allowQMem : Bool := false) :
    Except String (Option V × LState × List RuleId) :=
  match Isle.Interp.run program (sem ctx allowQMem) {} term args st with
  | .ok r => .ok (r.value, r.state, r.trace)
  | .error e => .error s!"ISLE {term}: {repr e}"

/-- The `InstructionData` of a terminator. -/
def termData (t : Clif.Terminator) : Except String V :=
  match t with
  | .jump _ => pure (instDataV "Jump" [opcodeV "Jump", .blockCalls [0]])
  | .brif c _ _ => pure (instDataV "Brif" [opcodeV "Brif", .value c, .blockCalls [0, 1]])
  | .brTable x _ _ => pure (instDataV "BranchTable" [opcodeV "BrTable", .value x, .op (.jumpTable 0)])
  | .ret vs => pure (instDataV "MultiAry" [opcodeV "Return", .values vs])
  | .trap c => pure (instDataV "Trap" [opcodeV "Trap", .op (.trapCode c)])
  | .returnCall .. => throw "return_call is not in E"
  | .tryCall .. | .tryCallIndirect .. => throw "try_call is not in E (lowered with tryCallData)"

/-- The actual selector input and output at one raw block offset. -/
structure LowerStmtReceipt where
  block : Nat
  offset : Nat
  inst : Nat
  before : LState
  after : LState
  results : List (List Reg)
  trace : List RuleId

/-- Lowering state of the driver. -/
structure DState where
  st : LState
  /-- Alias of each vreg (`set_vreg_alias`): the number of the vreg the rules returned for it.
  A reference keeps its own register class when resolved (the rules return a vreg of the
  value's class). -/
  alias : Array (Option Nat)
  blocks : Array VBlock := #[]
  /-- Edge blocks to append after the function's blocks. -/
  edges : Array VBlock := #[]
  nextLabel : Nat
  rules : Array RuleId := #[]
  receipts : Array LowerStmtReceipt := #[]

/-- The argument vregs of a branch to `bc` (Cranelift's branch block arguments). -/
def blockArgRegs (ctx : Ctx) (f : Clif.Function) (bc : Clif.BlockCall) :
    Except String (Array Reg) := do
  let some tb := f.block? bc.block | throw s!"unknown block{bc.block}"
  if tb.params.length != bc.args.length then throw s!"block{bc.block}: argument count"
  bc.args.toArray.mapM fun a => match ctx.valueReg? a with
    | some r => pure r
    | none => throw s!"unknown value v{a}"

/-- Cranelift's effective coldness of CLIF block `i` (`is_effectively_cold`). -/
def clifCold (f : Clif.Function) (i : Nat) : Bool :=
  match f.blocks[i]? with
  | some b => b.cold || (match b.term with | .trap _ => true | _ => false)
  | none => false

/-- The effective coldness of the lowered blocks `bs` (labels `0, 1, …` in order): a function
block's own, an edge block's (label beyond the function's blocks) that of its `jump` target. -/
def loweredCold (f : Clif.Function) (bs : Array VBlock) : Array Bool :=
  bs.map fun vb =>
    if vb.label < f.blocks.length then clifCold f vb.label
    else match vb.insts.back? with
      | some (.jump t) => clifCold f t
      | _ => false

/-- Check the root rule ID and source facts for a little-endian Q transfer. -/
def qMemRootIdB (ctx : Ctx) (id : RuleId) : Clif.Inst → Bool
  | .load .load (.vec sh) fl _ _ =>
      id == 1049 && sh.width == 128 && fl.endianness != some .big
  | .store .store (.vec sh) fl value _ _ =>
      id == 1075 && sh.width == 128 && fl.endianness != some .big &&
        decide (ctx.valueType? value = some (CTy.ofClif (.vec sh)))
  | _ => false

/-- The last trace entry is the enclosing lowering rule, not a nested helper. -/
def qMemTraceB (ctx : Ctx) (i : Clif.Inst) (tr : List RuleId) : Bool :=
  match tr.getLast? with
  | some id => qMemRootIdB ctx id i
  | none => false

/-- Follow a virtual-register alias chain without changing the register class. -/
def lowerFunction.resolve (alias : Array (Option Nat)) (fuel : Nat) (r : Reg) : Reg :=
  match fuel, r with
  | 0, _ => r
  | fuel + 1, .vreg n c => match (alias[n]?).join with
    | some o => lowerFunction.resolve alias fuel (.vreg o c)
    | none => r
  | _, _ => r

/-- Finalize the exact blocks and alias table built by the lowering loop. -/
def finishLoweredVCode (f : Clif.Function) (d : DState) : VCode :=
  let resolve := lowerFunction.resolve d.alias (d.alias.size + 1)
  let fixBlock (vb : VBlock) : VBlock :=
    { vb with insts := vb.insts.map (MInst.mapRegs resolve), branchArgs := vb.branchArgs.map resolve }
  let (_, slotBytes) := slotLayout f.slots
  { name := f.name, blocks := (d.blocks ++ d.edges).map fixBlock, classes := d.st.classes,
    slotBytes, outgoing := d.st.outgoing, rulesFired := d.rules,
    cold := loweredCold f (d.blocks ++ d.edges), edgeFrom := if d.edges.isEmpty then none else some f.blocks.length }

/-- Run the shared lowering loop before resolving aliases. A verifier can
inspect this exact driver state without a second lowering pass. -/
@[inline] def lowerFunctionWithState {α : Type} (allowQMem : Bool) (f : Clif.Function)
    (finish : Ctx → DState → α) (recordReceipts : Bool := false) : Except String α := do
  if !aapcsConv f.sig.callConv then
    throw s!"calling convention {repr f.sig.callConv}"
  let paramBytes ← if allowQMem then f.sig.params.mapM nativeQArgBytes else sigParamBytes f.sig
  if f.sig.returns.any (·.ty == .i128) then throw "i128 return value"
  if f.sig.params.any (·.purpose == .sret) && !f.sig.returns.isEmpty then
    throw "sret parameter together with return values (Cranelift rejects this)"
  if (abiRetRegs f.sig).isNone then throw "more than 8 return values of a register class"
  let (ctx, ranges, st0) ← buildCtx f allowQMem
  let blockIdx (b : Nat) : Except String Nat :=
    match f.blocks.findIdx? (·.id == b) with
    | some i => pure i
    | none => throw s!"unknown block{b}"
  let mut d : DState := { st := st0, alias := #[], nextLabel := f.blocks.length }
  for (b, bi) in f.blocks.zipIdx do
    let (start, stop) := ranges[bi]!
    let mut code : Array MInst := #[]
    -- gen_arg_setup
    if bi == 0 then
      let (locs, _) ← if allowQMem then nativeQParamLocs f.sig paramBytes else sigArgLocs f.sig
      let mut pairs : Array (Reg × Reg) := #[]
      for (((v, _), loc), bytes) in (b.params.zip locs).zip paramBytes do
        let some r := ctx.valueReg? v | throw s!"unknown value v{v}"
        match loc with
        | .reg p => pairs := pairs.push (r, p)
        | .stack off =>
          let am := AMode.fpOffset (16 + off)
          code := code.push (if allowQMem && bytes == 16 then .load .fpuLoad128 r am trustedFlags
            else stackArgLoad r bytes am)
      code := #[MInst.args pairs.toList] ++ code

    -- Body statements: native ABI externs are only needed for calls.
    for i in [start:stop - 1] do
      let info := ctx.insts[i]!
      let callABI := allowQMem && (match info.clif with
        | some (.call ..) | some (.callIndirect ..) => true
        | _ => false)
      let before := { d.st with emitted := #[] }
      let (out, st, n) ← runTerm ctx "lower" [.inst i] before callABI
      if allowQMem then
        match info.clif with
        | some (src@(.load _ (.vec _) ..)) | some (src@(.store _ (.vec _) ..)) =>
          if !qMemTraceB ctx src n then throw "native Q memory rule receipt disagrees with source"
        | _ => pure ()
      let some (.regsVec rss) := out
        | throw s!"no lowering rule for {(repr info.clif).pretty.take 80}"
      -- `lower.rs:953` zips the outputs with the results; only `nop` (no results, one
      -- `invalid_reg` output) has a different count, and its output is dropped.
      if rss.length != info.results.length && !info.results.isEmpty then
        throw "lowering produced a wrong number of results"
      if recordReceipts then
        d := { d with receipts := d.receipts.push ⟨bi, code.size, i, before, st, rss, n⟩ }
      let mut st := st
      let mut extra : Array MInst := #[]
      for (r, rs) in info.results.zip rss do
        let some vr := ctx.valueReg? r | throw s!"unknown value v{r}"
        match rs with
        | [.vreg o _] =>
          let (.vreg n _) := vr | throw "value register is not virtual"
          let alias := if d.alias.size ≤ n then d.alias ++ Array.replicate (n + 1 - d.alias.size) none
            else d.alias
          d := { d with alias := alias.set! n (some o) }
        | [out] => extra := extra.push (.mov .size64 vr out)
        | _ => throw "multi-register result"
      code := code ++ st.emitted ++ extra
      st := { st with emitted := #[] }
      d := { d with st, rules := d.rules ++ n.toArray }
    -- terminator. An sret signature's only ABI return is the struct pointer, in x8
    -- (`sigRets`, `retX`); the CLIF `return` carries no values, so the legalized return value
    -- is the sret parameter (`sretRet`, `abiTerm`), exactly what Cranelift's legalizer
    -- rewrites the terminator to, and `gen_return` returns it in x8 (`retRegsK`).
    let sretParam := sretRet f
    let data ← match b.term with
      | .tryCall .. | .tryCallIndirect .. => tryCallDataL f ctx b.term
      | _ => termData (abiTerm f b.term)
    if b.term matches .ret .. && sretParam.isEmpty && (sigRets f.sig != f.sig.returns) then
      throw "sret parameter is not an entry-block parameter"
    let ti := stop - 1
    let mut ctx' : Ctx := { ctx with insts := ctx.insts.set! ti ⟨data, [], [], none⟩ }
    let mut targets : Array Label := #[]
    let dests : List Clif.BlockCall := match b.term with
      | .jump bc => [bc]
      | .brif _ t e => [t, e]
      | .brTable _ dflt tbl => dflt :: tbl
      | _ => []
    let mut jumpArgs : Array Reg := #[]
    let mut tryInfo : Option TryInfo := none
    match b.term with
    | .jump bc =>
      jumpArgs ← blockArgRegs ctx f bc
      targets := targets.push (← blockIdx bc.block)
    | .tryCall _ _ et | .tryCallIndirect _ _ et =>
      -- `try_call` (lower.rs): vregs for the call's return values and exception payloads
      -- (`try_call_rets`/`try_call_payloads`; a payload in a return register shares the
      -- return's vreg, `set_vreg_alias`), then one edge block per successor (handlers, then
      -- the normal return) holding the `jump` with the successor's arguments: every
      -- successor of the call has a single predecessor, as regalloc2 requires of a branch
      -- with operands, and the handler edge blocks are the landing pads
      let (sig, items) ← exnTableOpndC f et
      let some ((retsL, paysL), st) := tryRegsOfC sig d.st
        | throw "try_call: more than 8 return values"
      if sig.returns.any (·.ty == .i128) then throw "try_call returning i128"
      let rets := retsL.toArray
      let pays := paysL.toArray
      d := { d with st }
      let nh := et.handlers.length
      for (td, k) in et.dests.zipIdx do
        let tl ← blockIdx td.block
        let some tb := f.block? td.block | throw s!"unknown block{td.block}"
        if tb.params.length != td.args.length then throw s!"block{td.block}: argument count"
        let args ← td.args.toArray.mapM fun
          | .val v => match ctx.valueReg? v with
            | some r => pure r
            | none => throw s!"unknown value v{v}"
          | .ret i => if k < nh then throw s!"try_call: ret{i} on an exception edge"
            else match rets[i]? with
              | some r => pure r
              | none => throw s!"try_call: ret{i} out of range"
          | .exn i => if k == nh then throw s!"try_call: exn{i} on the normal-return edge"
            else match pays[i]? with
              | some r => pure r
              | none => throw s!"try_call: exn{i} out of range"
        let l := d.nextLabel
        d := { d with nextLabel := l + 1,
                      edges := d.edges.push { label := l, insts := #[MInst.jump tl], branchArgs := args } }
        targets := targets.push l
      ctx' := { ctx' with tryRegs := (rets.toList, pays.toList) }
      tryInfo ← match tryInfoOf sig items targets.toList with
        | some t => pure (some t)
        | none => throw "try_call: successor count"
    | _ =>
      for bc in dests do
        let tl ← blockIdx bc.block
        if bc.args.isEmpty then targets := targets.push tl
        else
          let args ← blockArgRegs ctx f bc
          let l := d.nextLabel
          d := { d with nextLabel := l + 1,
                        edges := d.edges.push { label := l, insts := #[MInst.jump tl], branchArgs := args } }
          targets := targets.push l
    let (term, args) : String × List V := match b.term with
      | .ret _ | .trap _ => ("lower", [.inst ti])
      | _ => ("lower_branch", [.inst ti, .labels targets.toList])
    let (out, st, n) ← runTerm ctx' term args { d.st with emitted := #[] } allowQMem
    if out.isNone then throw s!"no lowering rule for terminator {(repr b.term).pretty.take 80}"
    -- the call a `try_call` rule emits last becomes the `tryCall` terminator (its
    -- `CallInfo` with `try_call_info`: `gen_call_info` ignores the `OptionTryCallInfo`)
    let emitted ← match tryInfo with
      | none => pure st.emitted
      | some t => match st.emitted.back? with
        | some (.call c) => pure (st.emitted.pop.push (.tryCall c t))
        | _ => throw "try_call: the lowering does not end in a call"
    code := code ++ emitted
    let params ← if bi == 0 then pure #[] else
      b.params.toArray.mapM fun (v, _) => match ctx.valueReg? v with
        | some r => pure r
        | none => throw s!"unknown value v{v}"
    d := { d with st := { st with emitted := #[] }, rules := d.rules ++ n.toArray,
                  blocks := d.blocks.push { label := bi, insts := code, params, branchArgs := jumpArgs } }
  pure (finish ctx d)

/-- Lower one function to VCode. The native Q mode is not an executable admission check. -/
def lowerFunctionWithQMem (allowQMem : Bool) (f : Clif.Function) : Except String VCode :=
  lowerFunctionWithState allowQMem f fun _ d => finishLoweredVCode f d

/-- Lower one function using the scalar driver. -/
def lowerFunction (f : Clif.Function) : Except String VCode := lowerFunctionWithQMem false f

end Backend
