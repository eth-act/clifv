import FV.Isle.Generated.Ids

/-!
# The extern extractor classes of the ISLE abstract interpretation

The term lists of `FV/Backend/Proof/IselFlowCheck.lean` that the decided rule tables evaluate
(`DefGenTabCheck.lean`); `IselFlowCheck` imports this module.
-/

namespace Backend.Proof.Flow

open Isle Isle.Aarch64

/-- Extern extractors whose outputs hold no register, value, instruction nor MInst data.
#35: `shuffle32_from_imm`/`shuffle64_from_imm` (lane indices of a shuffle immediate, reached by
`lower_fmla`'s vector rules of the `fma` closure; `externExtract` does not model them). -/
def clean0Ext : List TermId :=
  [TId.value_type, TId.i64_from_iconst, TId.little_or_native_endian, TId.u64_from_imm64,
   TId.nonzero_u64_from_imm64, TId.imm12_from_u64, TId.i32_from_i64, TId.u8_from_u64,
   TId.single_target, TId.two_targets, TId.jump_table_targets, TId.symbol_value_data,
   TId.block_array_2, TId.func_ref_data, TId.multi_lane, TId.dynamic_lane, TId.not_i64x2,
   TId.use_lse, TId.use_dotprod, TId.use_i8mm, TId.sign_return_address_disabled, TId.tls_model,
   TId.exception_sig, TId.offset32, TId.u32_from_ieee32, TId.u64_from_ieee64, TId.u16_from_u32,
   TId.u32_from_u64, TId.u64_low32_bits_unset, TId.shuffle32_from_imm, TId.shuffle64_from_imm]

/-- Extern extractors whose outputs are CLIF values or instructions reached from input values. -/
def valueExt : List TermId :=
  [TId.def_inst, TId.maybe_uextend, TId.extended_value_from_value, TId.is_second_result,
   TId.value_list_slice, TId.value_slice_unwrap, TId.value_array_2, TId.value_array_3]

end Backend.Proof.Flow
