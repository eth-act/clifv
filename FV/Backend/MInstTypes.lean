import FV.Isle.Generated.Ids

/-!
# ISLE value types and load/store kinds of the aarch64 backend

The parts of `FV/Backend/MInst.lean` and `FV/Backend/Isel.lean` that the decided ISLE rule tables
evaluate (`FV/Backend/Proof/DefGenTabCheck.lean`, `KillTabCheck.lean`): the CLIF types as the rules
see them (`CTy`), the load/store kinds and the type predicates of the extern extractors
(`tyPred`). They depend on the generated ISLE ids only, so a change of the instruction model or of
the selector does not rebuild those tables. `MInst` and `Isel` import this module.
-/

namespace Backend

open Isle

/-! ## CLIF types as seen by the ISLE rules (`Type` values) -/

/-- A Cranelift `Type`: scalar integers `I8..I128`, floats, fixed vectors and `INVALID` (the
type of an instruction without results). Only what the rules mention. -/
inductive CTy where
  | invalid
  | int (bits : Nat)
  | float (bits : Nat)
  | vec (laneBits lanes : Nat) (isFloat : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace CTy
/-- `Type::bits`. -/
def bits : CTy → Nat
  | .invalid => 0 | .int b => b | .float b => b | .vec lb n _ => lb * n
/-- `Type::lane_bits`. -/
def laneBits : CTy → Nat
  | .invalid => 0 | .int b => b | .float b => b | .vec lb _ _ => lb
def bytes (t : CTy) : Nat := t.bits / 8
def isInt : CTy → Bool
  | .int _ => true | _ => false
def isFloat : CTy → Bool
  | .float _ => true | _ => false
def isVector : CTy → Bool
  | .vec .. => true | _ => false
def laneCount : CTy → Nat
  | .vec _ n _ => n | .invalid => 0 | _ => 1
end CTy

/-! ## Load and store kinds -/

inductive LoadOp where
  | uload8 | sload8 | uload16 | sload16 | uload32 | sload32 | uload64 | fpuLoad128
  deriving DecidableEq, Repr, Inhabited, BEq

inductive StoreOp where
  | store8 | store16 | store32 | store64 | fpuStore128
  deriving DecidableEq, Repr, Inhabited, BEq

open Isle.Aarch64

abbrev tyMInst : TypeId := TyId.MInst

def loadOpOfIdx? : Nat → Option LoadOp
  | VIdx.MInst.ULoad8 => some .uload8 | VIdx.MInst.SLoad8 => some .sload8
  | VIdx.MInst.ULoad16 => some .uload16 | VIdx.MInst.SLoad16 => some .sload16
  | VIdx.MInst.ULoad32 => some .uload32 | VIdx.MInst.SLoad32 => some .sload32
  | VIdx.MInst.ULoad64 => some .uload64 | _ => none

def storeOpOfIdx? : Nat → Option StoreOp
  | VIdx.MInst.Store8 => some .store8 | VIdx.MInst.Store16 => some .store16
  | VIdx.MInst.Store32 => some .store32 | VIdx.MInst.Store64 => some .store64 | _ => none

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

end Backend
