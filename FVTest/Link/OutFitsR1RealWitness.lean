import FV.Link.TypedStockShared
import FV.Backend.Lowering.StockMemorySinkExtNI
import FVTest.Link.OutFitsR1Witness

/-! # blake3's `test_hash_many_fn` under the typed checks over the invoked externs (#1086)

blake3 1.8.7 (git tag), `cargo fv test` (plain, debug), its test executable: cg_clif's unoptimised dumps, decoded
(`split/*.unopt.clif`), of four of its functions:
* `_RNxC6blake312H8VyKrN06y6O` (`neon::test::test_hash_many#1`) takes the addresses of
  `_RNxC6blake312HeeNT2KrHqJT` and `_RNxC6blake312HiBLLRjIXZVt` (`neon::hash_many::<1024>`, `::<64>`: ten parameters,
  two on the stack) and passes them to
* `_RNxC6blake312HaAaAld6ttcY` (`test::test_hash_many_fn`), which calls them through the pointers
  (`call_indirect sig20`, `sig24`, ten arguments, two on the stack).

The program here is these four functions. Their other callees and data objects are outside the program, at
addresses of the outside code. The Stock route is `lean-link`'s first, `Stock.MemorySinkExt.lowerValidated`.

* **Before #1086** the typed checks failed (`stockFailsR`): `test_hash_many#1` on `outFits` (its outgoing area is
  empty), `test_hash_many_fn` on `indScope/indSig` (an indirect call may enter a function with stack-passed
  parameters) and on `subset: indirect-call signatures`. `okBTSR` is false. In blake3's test executable (debug,
  CrateSurvey6) link-check left out these two, `portable::test::test_hash_many#1` (`outFits`) and the 4 callers
  of the three (3,307 of 3,314 functions).
* **Since #1086** they hold (`okBTSRI`), `attemptT` writes the executable, and `attemptT_correct` applies to
  `test_hash_many_fn` and `test_hash_many#1` (`correct_applies_fn`, `correct_applies_t1`): every run of
  `test_hash_many_fn`, through its indirect calls with stack-passed arguments, is refined by the executable's.

Decided by `native_decide` (witness only): `lake build FVTest.Link.OutFitsR1RealWitness`. -/

namespace E2E.OutFitsR1RealWitness
set_option autoImplicit false
open E2E E2E.LinkCheck Link Backend Backend.Proof Backend.Proof.Driver
open E2E.BinCheck E2E.Elf E2E.SemanticBinary E2E.SemanticExecBytes
open E2E.DeadCleanupExecutableWitness (placeholder)
open E2E.OutFitsR1Witness (failsWith AppliesAt applies_at)

/-- blake3's `neon::test::test_hash_many#1`: the addresses of `neon::hash_many::<1024>` and `::<64>` (`func_addr`), passed to `test_hash_many_fn`. -/
def srcT1 : String := "set regalloc_algorithm=backtracking
set opt_level=none
set tls_model=elf_gd
set stack_switch_model=none
set libcall_call_conv=isa_default
set probestack_size_log2=12
set probestack_strategy=inline
set bb_padding_log2_minus_one=0
set log2_min_function_alignment=0
set regalloc_checker=0
set regalloc_verbose_logs=0
set enable_alias_analysis=1
set enable_verifier=0
set is_pic=1
set use_colocated_libcalls=0
set enable_nan_canonicalization=0
set enable_pinned_reg=0
set enable_llvm_abi_extensions=1
set enable_multi_ret_implicit_sret=0
set unwind_info=1
set preserve_frame_pointers=1
set machine_code_cfg_info=0
set enable_probestack=1
set enable_heap_access_spectre_mitigation=1
set enable_table_access_spectre_mitigation=1
set enable_incremental_compilation_cache_checks=0
set enable_compact_unwind_abi=0
target aarch64 has_lse=0 has_pauth=0 has_fp16=0 has_dotprod=0 has_i8mm=0 sign_return_address_all=0 sign_return_address=0 sign_return_address_with_bkey=0 use_bti=0 use_csdb=0

function %_RNxC6blake312H8VyKrN06y6O() system_v {
    sig0 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig1 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig2 = (i64, i64) system_v
    fn0 = colocated %_RNxC6blake312HeeNT2KrHqJT(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    fn1 = colocated %_RNxC6blake312HiBLLRjIXZVt(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    fn2 = colocated %_RNxC6blake312HaAaAld6ttcY(i64, i64) system_v

block0:
    nop
    jump block1

block1:
    nop
    v0 = func_addr.i64 fn0
    v1 = func_addr.i64 fn1
    nop
    call fn2(v0, v1)
    jump block2

block2:
    nop
    return
}
"

/-- blake3's `test::test_hash_many_fn`: indirect calls of its two function-pointer arguments with ten parameters (`sig20`, `sig24`), two of them on the stack. -/
def srcFn : String := "set regalloc_algorithm=backtracking
set opt_level=none
set tls_model=elf_gd
set stack_switch_model=none
set libcall_call_conv=isa_default
set probestack_size_log2=12
set probestack_strategy=inline
set bb_padding_log2_minus_one=0
set log2_min_function_alignment=0
set regalloc_checker=0
set regalloc_verbose_logs=0
set enable_alias_analysis=1
set enable_verifier=0
set is_pic=1
set use_colocated_libcalls=0
set enable_nan_canonicalization=0
set enable_pinned_reg=0
set enable_llvm_abi_extensions=1
set enable_multi_ret_implicit_sret=0
set unwind_info=1
set preserve_frame_pointers=1
set machine_code_cfg_info=0
set enable_probestack=1
set enable_heap_access_spectre_mitigation=1
set enable_table_access_spectre_mitigation=1
set enable_incremental_compilation_cache_checks=0
set enable_compact_unwind_abi=0
target aarch64 has_lse=0 has_pauth=0 has_fp16=0 has_dotprod=0 has_i8mm=0 sign_return_address_all=0 sign_return_address=0 sign_return_address_with_bkey=0 use_bti=0 use_csdb=0

function %_RNxC6blake312HaAaAld6ttcY(i64, i64) system_v {
    ss0 = explicit_slot 24, align = 8
    ss1 = explicit_slot 40, align = 8
    ss2 = explicit_slot 40, align = 8
    ss3 = explicit_slot 16, align = 8
    ss4 = explicit_slot 8, align = 8
    ss5 = explicit_slot 16, align = 8
    ss6 = explicit_slot 8, align = 8
    ss7 = explicit_slot 16, align = 8
    ss8 = explicit_slot 8, align = 8
    ss9 = explicit_slot 16, align = 8
    ss10 = explicit_slot 16, align = 8
    ss11 = explicit_slot 31744
    ss12 = explicit_slot 256, align = 8
    ss13 = explicit_slot 16, align = 8
    ss14 = explicit_slot 16, align = 8
    ss15 = explicit_slot 16, align = 8
    ss16 = explicit_slot 16, align = 8
    ss17 = explicit_slot 8, align = 8
    ss18 = explicit_slot 8, align = 8
    ss19 = explicit_slot 8, align = 8
    ss20 = explicit_slot 992
    ss21 = explicit_slot 1
    ss22 = explicit_slot 992
    ss23 = explicit_slot 1
    ss24 = explicit_slot 16, align = 8
    ss25 = explicit_slot 16, align = 8
    ss26 = explicit_slot 16, align = 8
    ss27 = explicit_slot 16, align = 8
    ss28 = explicit_slot 8, align = 8
    ss29 = explicit_slot 16, align = 8
    ss30 = explicit_slot 8, align = 8
    ss31 = explicit_slot 16, align = 8
    ss32 = explicit_slot 8, align = 8
    ss33 = explicit_slot 16, align = 8
    ss34 = explicit_slot 16, align = 8
    ss35 = explicit_slot 16, align = 8
    ss36 = explicit_slot 8, align = 8
    ss37 = explicit_slot 8, align = 8
    ss38 = explicit_slot 16, align = 8
    ss39 = explicit_slot 8, align = 8
    ss40 = explicit_slot 8, align = 8
    ss41 = explicit_slot 1
    ss42 = explicit_slot 16, align = 8
    ss43 = explicit_slot 256, align = 8
    ss44 = explicit_slot 16, align = 8
    ss45 = explicit_slot 16, align = 8
    ss46 = explicit_slot 16, align = 8
    ss47 = explicit_slot 16, align = 8
    ss48 = explicit_slot 8, align = 8
    ss49 = explicit_slot 8, align = 8
    ss50 = explicit_slot 8, align = 8
    ss51 = explicit_slot 992
    ss52 = explicit_slot 1
    ss53 = explicit_slot 992
    ss54 = explicit_slot 1
    ss55 = explicit_slot 16, align = 8
    ss56 = explicit_slot 16, align = 8
    ss57 = explicit_slot 16, align = 8
    ss58 = explicit_slot 16, align = 8
    ss59 = explicit_slot 8, align = 8
    ss60 = explicit_slot 16, align = 8
    ss61 = explicit_slot 8, align = 8
    ss62 = explicit_slot 16, align = 8
    ss63 = explicit_slot 8, align = 8
    ss64 = explicit_slot 16, align = 8
    ss65 = explicit_slot 16, align = 8
    ss66 = explicit_slot 16, align = 8
    ss67 = explicit_slot 8, align = 8
    ss68 = explicit_slot 8, align = 8
    ss69 = explicit_slot 16, align = 8
    ss70 = explicit_slot 8, align = 8
    ss71 = explicit_slot 8, align = 8
    ss72 = explicit_slot 1
    ss73 = explicit_slot 16, align = 8
    ss74 = explicit_slot 24, align = 8
    gv0 = symbol colocated %c_Ldata304
    gv1 = symbol colocated %c_Ldata305
    gv2 = symbol colocated %c_Ldata306
    gv3 = symbol colocated %c_Ldata307
    gv4 = symbol colocated %c_Ldata308
    gv5 = symbol colocated %c_Ldata309
    gv6 = symbol colocated %c_Ldata30a
    gv7 = symbol colocated %c_Ldata30b
    gv8 = symbol colocated %c_Ldata30c
    gv9 = symbol colocated %c_Ldata30d
    gv10 = symbol colocated %c_Ldata30e
    gv11 = symbol colocated %c_Ldata30f
    gv12 = symbol colocated %c_Ldata310
    gv13 = symbol colocated %c_Ldata311
    gv14 = symbol colocated %c_Ldata312
    gv15 = symbol colocated %c_Ldata313
    gv16 = symbol colocated %c_Ldata314
    gv17 = symbol colocated %c_Ldata315
    gv18 = symbol colocated %c_Ldata316
    gv19 = symbol colocated %c_Ldata317
    gv20 = symbol colocated %c_Ldata318
    gv21 = symbol colocated %c_Ldata319
    gv22 = symbol colocated %c_Ldata31a
    gv23 = symbol colocated %c_Ldata31b
    gv24 = symbol colocated %c_Ldata31c
    gv25 = symbol colocated %c_Ldata31d
    gv26 = symbol colocated %c_Ldata31e
    gv27 = symbol colocated %c_Ldata31f
    gv28 = symbol colocated %c_Ldata320
    gv29 = symbol colocated %c_Ldata321
    gv30 = symbol colocated %c_Ldata322
    gv31 = symbol colocated %c_Ldata30f
    gv32 = symbol colocated %c_Ldata323
    gv33 = symbol colocated %c_Ldata324
    gv34 = symbol colocated %c_Ldata325
    gv35 = symbol colocated %c_Ldata326
    gv36 = symbol colocated %c_Ldata327
    gv37 = symbol colocated %c_Ldata328
    gv38 = symbol colocated %c_Ldata329
    gv39 = symbol colocated %c_Ldata32a
    sig0 = (i64 sret, i64) system_v
    sig1 = (i64, i64, i64) -> i64 system_v
    sig2 = (i64) -> i64, i64 system_v
    sig3 = (i64 sret, i64) system_v
    sig4 = (i64) system_v
    sig5 = (i64, i64) -> i64, i64 system_v
    sig6 = (i64, i64) system_v
    sig7 = (i64, i32, i64) -> i64 system_v
    sig8 = (i64, i64) system_v
    sig9 = (i64 sret, i64) system_v
    sig10 = (i64, i64) -> i64, i64 system_v
    sig11 = (i64) -> i64, i64 system_v
    sig12 = (i64) system_v
    sig13 = (i64, i32, i64) -> i64 system_v
    sig14 = (i64) -> i64, i64 system_v
    sig15 = (i64, i64, i64) -> i64, i64 system_v
    sig16 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig17 = (i64, i64) -> i64 system_v
    sig18 = (i64, i64) -> i64 system_v
    sig19 = (i64, i64, i64) system_v
    sig20 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig21 = (i64, i32, i64) -> i64 system_v
    sig22 = (i64) -> i64, i64 system_v
    sig23 = (i64, i64, i64) -> i64, i64 system_v
    sig24 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig25 = (i64, i64) -> i64, i64 system_v
    sig26 = (i64) -> i64, i64 system_v
    sig27 = (i64 sret, i64) system_v
    sig28 = (i64 sret, i64) system_v
    sig29 = (i64, i64) -> i64, i64 system_v
    sig30 = (i64, i64) system_v
    sig31 = (i64) system_v
    sig32 = (i64, i64, i64) -> i64, i64 system_v
    sig33 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig34 = (i64) system_v
    sig35 = (i64, i64, i64) -> i64, i64 system_v
    sig36 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig37 = (i64, i64) -> i8 uext system_v
    sig38 = (i8, i64, i64, i64, i64, i64) system_v
    sig39 = (i64, i64) -> i64, i64 system_v
    sig40 = (i64) -> i64, i64 system_v
    sig41 = (i64) system_v
    sig42 = (i64, i32, i64) -> i64 system_v
    sig43 = (i64) -> i64, i64 system_v
    sig44 = (i64) system_v
    sig45 = (i64, i64, i64) -> i64, i64 system_v
    sig46 = (i64) system_v
    sig47 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig48 = (i64, i64) -> i64 system_v
    sig49 = (i64, i64) -> i64 system_v
    sig50 = (i64, i64, i64) system_v
    sig51 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig52 = (i64, i32, i64) -> i64 system_v
    sig53 = (i64) -> i64, i64 system_v
    sig54 = (i64, i64, i64) -> i64, i64 system_v
    sig55 = (i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    sig56 = (i64, i64) -> i64, i64 system_v
    sig57 = (i64) -> i64, i64 system_v
    sig58 = (i64 sret, i64) system_v
    sig59 = (i64) system_v
    sig60 = (i64, i64) -> i64, i64 system_v
    sig61 = (i64, i64) system_v
    sig62 = (i64) system_v
    sig63 = (i64, i64, i64) -> i64, i64 system_v
    sig64 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig65 = (i64) system_v
    sig66 = (i64, i64, i64) -> i64, i64 system_v
    sig67 = (i64, i64, i64, i64) -> i64, i64 system_v
    sig68 = (i64, i64) -> i8 uext system_v
    sig69 = (i8, i64, i64, i64, i64, i64) system_v
    sig70 = (i64) system_v
    sig71 = (i64) system_v
    sig72 = () system_v
    sig73 = (i64) system_v
    sig74 = () system_v
    sig75 = (i64) system_v
    sig76 = () system_v
    sig77 = (i64) system_v
    fn0 = colocated %_RNxC6blake312HacskUxlaXGP(i64 sret, i64) system_v
    fn1 = %memcpy(i64, i64, i64) -> i64 system_v
    fn2 = colocated %_RNxC6blake312H997n0Aep1ag(i64) -> i64, i64 system_v
    fn3 = colocated %_RNxC6blake312HiLQI5f1hbPp(i64 sret, i64) system_v
    fn4 = colocated %_RNxC6blake312HcG30pNX3whX(i64) system_v
    fn5 = colocated %_RNxC6blake312Hi0KfQPh1YXG(i64, i64) -> i64, i64 system_v
    fn6 = %_RNvNtNtCs3MAM2mGmp5g_3std2io5stdio7__eprint(i64, i64) system_v
    fn7 = %memset(i64, i32, i64) -> i64 system_v
    fn8 = colocated %_RNxC6blake311HA4ZeKYgQf3(i64, i64) system_v
    fn9 = colocated %_RNxC6blake312HlyIq1umUHti(i64 sret, i64) system_v
    fn10 = %_RNxC14reference_impl12HgoLMxKmGJWz(i64, i64) -> i64, i64 system_v
    fn11 = %_RNxC14reference_impl12H99FTtfALg8g(i64) -> i64, i64 system_v
    fn12 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn13 = %memset(i64, i32, i64) -> i64 system_v
    fn14 = colocated %_RNxC6blake312Hj4YkgTlxHdM(i64) -> i64, i64 system_v
    fn15 = colocated %_RNxC6blake311HS3sBlhazKz(i64, i64, i64) -> i64, i64 system_v
    fn16 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn17 = colocated %_RNxC6blake312HcQHPGRnA5HH(i64, i64) -> i64 system_v
    fn18 = colocated %_RNxC6blake312HhUw0p7Ae5gg(i64, i64) -> i64 system_v
    fn19 = colocated %_RNxC6blake311HLn1tSBX4NE(i64, i64, i64) system_v
    fn20 = colocated %_RNxC6blake312HceSUbHHD5hw(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    fn21 = %memset(i64, i32, i64) -> i64 system_v
    fn22 = colocated %_RNxC6blake312Hj4YkgTlxHdM(i64) -> i64, i64 system_v
    fn23 = colocated %_RNxC6blake312HeYhRER7m3OH(i64, i64, i64) -> i64, i64 system_v
    fn24 = %_RNxC14reference_impl12HgoLMxKmGJWz(i64, i64) -> i64, i64 system_v
    fn25 = %_RNxC14reference_impl12H99FTtfALg8g(i64) -> i64, i64 system_v
    fn26 = colocated %_RNxC6blake312HiLQI5f1hbPp(i64 sret, i64) system_v
    fn27 = colocated %_RNxC6blake312HhHdGWG8hR2p(i64 sret, i64) system_v
    fn28 = colocated %_RNxC6blake312HhuyissjLYTg(i64, i64) -> i64, i64 system_v
    fn29 = %_RNvNtNtCs3MAM2mGmp5g_3std2io5stdio7__eprint(i64, i64) system_v
    fn30 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn31 = colocated %_RNxC6blake312H41p3qHzksDw(i64, i64, i64) -> i64, i64 system_v
    fn32 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn33 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn34 = colocated %_RNxC6blake312H41p3qHzksDw(i64, i64, i64) -> i64, i64 system_v
    fn35 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn36 = colocated %_RNxC6blake312Hk5ne5QUrmpT(i64, i64) -> i8 uext system_v
    fn37 = colocated %_RNxC6blake312H3pQnChQbLgi(i8, i64, i64, i64, i64, i64) system_v
    fn38 = %_RNxC14reference_impl12HgoLMxKmGJWz(i64, i64) -> i64, i64 system_v
    fn39 = %_RNxC14reference_impl12H99FTtfALg8g(i64) -> i64, i64 system_v
    fn40 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn41 = %memset(i64, i32, i64) -> i64 system_v
    fn42 = colocated %_RNxC6blake312Hcx3yeYUjxd8(i64) -> i64, i64 system_v
    fn43 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn44 = colocated %_RNxC6blake311HS3sBlhazKz(i64, i64, i64) -> i64, i64 system_v
    fn45 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn46 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn47 = colocated %_RNxC6blake312HhRmkn4z7WZ7(i64, i64) -> i64 system_v
    fn48 = colocated %_RNxC6blake312H9QrFcYnGERv(i64, i64) -> i64 system_v
    fn49 = colocated %_RNxC6blake312H4DLTA5Wdg4i(i64, i64, i64) system_v
    fn50 = colocated %_RNxC6blake312HbhhSVDQidWG(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v
    fn51 = %memset(i64, i32, i64) -> i64 system_v
    fn52 = colocated %_RNxC6blake312Hcx3yeYUjxd8(i64) -> i64, i64 system_v
    fn53 = colocated %_RNxC6blake312H9hVFF6TNngi(i64, i64, i64) -> i64, i64 system_v
    fn54 = %_RNxC14reference_impl12HgoLMxKmGJWz(i64, i64) -> i64, i64 system_v
    fn55 = %_RNxC14reference_impl12H99FTtfALg8g(i64) -> i64, i64 system_v
    fn56 = colocated %_RNxC6blake312HiLQI5f1hbPp(i64 sret, i64) system_v
    fn57 = colocated %_RNxC6blake312H5MM9UoqBQcv(i64) system_v
    fn58 = colocated %_RNxC6blake312HhuyissjLYTg(i64, i64) -> i64, i64 system_v
    fn59 = %_RNvNtNtCs3MAM2mGmp5g_3std2io5stdio7__eprint(i64, i64) system_v
    fn60 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn61 = colocated %_RNxC6blake312H41p3qHzksDw(i64, i64, i64) -> i64, i64 system_v
    fn62 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn63 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn64 = colocated %_RNxC6blake312H41p3qHzksDw(i64, i64, i64) -> i64, i64 system_v
    fn65 = colocated %_RNxC6blake312HjHDTpVzx1nz(i64, i64, i64, i64) -> i64, i64 system_v
    fn66 = colocated %_RNxC6blake312Hk5ne5QUrmpT(i64, i64) -> i8 uext system_v
    fn67 = colocated %_RNxC6blake312H3pQnChQbLgi(i8, i64, i64, i64, i64, i64) system_v
    fn68 = colocated %_RNxC6blake312HfNz21hdIxRz(i64) system_v
    fn69 = colocated %_RNxC6blake312H5MM9UoqBQcv(i64) system_v
    fn70 = %_RNvNtCsazjiGSRkgVH_4core9panicking16panic_in_cleanup() system_v
    fn71 = colocated %_RNxC6blake312HfNz21hdIxRz(i64) system_v
    fn72 = %_RNvNtCsazjiGSRkgVH_4core9panicking16panic_in_cleanup() system_v
    fn73 = colocated %_RNxC6blake312HcG30pNX3whX(i64) system_v
    fn74 = %_RNvNtCsazjiGSRkgVH_4core9panicking16panic_in_cleanup() system_v
    fn75 = %_Unwind_Resume(i64) system_v

block0(v0: i64, v1: i64):
    nop
    jump block1

block1:
    nop
    v2 = iconst.i32 -1
    v3 = uextend.i64 v2
    v4 = iconst.i32 2147483647
    v5 = sextend.i64 v4
    v6 = iconst.i64 0
    v7 = iconst.i64 0
    v8 = iconst.i64 8
    v9 = imul.i64 v7, v8
    v10 = stack_addr.i64 ss0
    v11 = iadd.i64 v10, v9
    store.i64 notrap v6, v11
    v12 = iconst.i64 1
    v13 = iconst.i64 8
    v14 = imul.i64 v12, v13
    v15 = stack_addr.i64 ss0
    v16 = iadd.i64 v15, v14
    store.i64 notrap v3, v16
    v17 = iconst.i64 2
    v18 = iconst.i64 8
    v19 = imul.i64 v17, v18
    v20 = stack_addr.i64 ss0
    v21 = iadd.i64 v20, v19
    store.i64 notrap v5, v21
    v22 = stack_addr.i64 ss1
    v23 = stack_addr.i64 ss0
    v24 = stack_addr.i64 ss74
    v25 = load.i64 notrap aligned v23
    v26 = load.i64 notrap aligned v23+8
    v27 = load.i64 notrap aligned v23+16
    store.i64 notrap aligned v25, v24
    store.i64 notrap aligned v26, v24+8
    store.i64 notrap aligned v27, v24+16
    v28 = stack_addr.i64 ss74
    nop
    call fn0(v22, v28)
    jump block2

block2:
    nop
    v29 = stack_addr.i64 ss1
    v30 = stack_addr.i64 ss2
    v31 = iconst.i64 40
    v32 = call fn1(v30, v29, v31)
    jump block3(v0, v1)

block3(v680: i64, v689: i64):
    nop
    v33 = stack_addr.i64 ss2
    nop
    try_call fn2(v33), sig2, block86(ret0, ret1), [ tag0: block87(exn0) ]

block87(v34: i64) cold:
    jump block82(v34)

block86(v35: i64, v36: i64):
    nop
    v37 = stack_addr.i64 ss3
    store.i64 notrap v35, v37
    v38 = stack_addr.i64 ss3+8
    store.i64 notrap v36, v38
    jump block4

block4:
    nop
    v39 = stack_addr.i64 ss3
    v40 = load.i64 notrap v39
    v41 = iconst.i64 4294967295
    v42 = icmp.i64 ugt v40, v41
    brif.i8 v42, block5, block88

block88:
    v43 = ireduce.i32 v40
    br_table v43, block5, [block7, block6]

block5 cold:
    nop
    trap user1

block6:
    nop
    v44 = stack_addr.i64 ss3+8
    v45 = load.i64 notrap v44
    v46 = stack_addr.i64 ss4
    store.i64 notrap v45, v46
    v47 = stack_addr.i64 ss4
    v48 = stack_addr.i64 ss8
    store.i64 notrap v47, v48
    v49 = stack_addr.i64 ss8
    v50 = symbol_value.i64 gv0
    v51 = stack_addr.i64 ss7
    store.i64 notrap v49, v51
    v52 = stack_addr.i64 ss7+8
    store.i64 notrap v50, v52
    v53 = stack_addr.i64 ss7
    v54 = stack_addr.i64 ss6
    store.i64 notrap v53, v54
    v55 = stack_addr.i64 ss6
    v56 = load.i64 notrap v55
    v57 = stack_addr.i64 ss10
    nop
    try_call fn3(v57, v56), sig3, block89, [ tag0: block90(exn0) ]

block90(v58: i64) cold:
    jump block82(v58)

block89:
    nop
    jump block8

block7:
    nop
    v59 = stack_addr.i64 ss2
    call fn4(v59)
    jump block79

block8:
    nop
    v60 = iconst.i64 0
    v61 = iconst.i64 16
    v62 = imul.i64 v60, v61
    v63 = stack_addr.i64 ss9
    v64 = iadd.i64 v63, v62
    v65 = stack_addr.i64 ss10
    v66 = load.i64 notrap aligned v65
    v67 = load.i64 notrap aligned v65+8
    store.i64 notrap aligned v66, v64
    store.i64 notrap aligned v67, v64+8
    v68 = symbol_value.i64 gv1
    v69 = stack_addr.i64 ss9
    nop
    try_call fn5(v68, v69), sig5, block91(ret0, ret1), [ tag0: block92(exn0) ]

block92(v70: i64) cold:
    jump block82(v70)

block91(v71: i64, v72: i64):
    nop
    v73 = stack_addr.i64 ss5
    store.i64 notrap v71, v73
    v74 = stack_addr.i64 ss5+8
    store.i64 notrap v72, v74
    jump block9

block9:
    nop
    v75 = stack_addr.i64 ss5
    v76 = load.i64 notrap v75
    v77 = stack_addr.i64 ss5+8
    v78 = load.i64 notrap v77
    nop
    try_call fn6(v76, v78), sig6, block93, [ tag0: block94(exn0) ]

block94(v79: i64) cold:
    jump block82(v79)

block93:
    nop
    jump block10

block10:
    nop
    v80 = iconst.i8 0
    v81 = iconst.i64 31744
    v82 = stack_addr.i64 ss11
    v83 = uextend.i32 v80
    v84 = call fn7(v82, v83, v81)
    v85 = stack_addr.i64 ss11
    v86 = iconst.i64 31744
    nop
    try_call fn8(v85, v86), sig8, block95, [ tag0: block96(exn0) ]

block96(v87: i64) cold:
    jump block82(v87)

block95:
    nop
    jump block11

block11:
    nop
    v88 = symbol_value.i64 gv2
    v89 = stack_addr.i64 ss12
    nop
    try_call fn9(v89, v88), sig9, block97, [ tag0: block98(exn0) ]

block98(v90: i64) cold:
    jump block82(v90)

block97:
    nop
    jump block12

block12:
    nop
    v91 = iconst.i64 0
    v92 = stack_addr.i64 ss14
    store.i64 notrap v91, v92
    v93 = iconst.i64 31
    v94 = stack_addr.i64 ss14+8
    store.i64 notrap v93, v94
    v95 = stack_addr.i64 ss14
    v96 = load.i64 notrap v95
    v97 = stack_addr.i64 ss14+8
    v98 = load.i64 notrap v97
    nop
    try_call fn10(v96, v98), sig10, block99(ret0, ret1), [ tag0: block100(exn0) ]

block100(v99: i64) cold:
    jump block81(v99)

block99(v100: i64, v101: i64):
    nop
    v102 = stack_addr.i64 ss13
    store.i64 notrap v100, v102
    v103 = stack_addr.i64 ss13+8
    store.i64 notrap v101, v103
    jump block13

block13:
    nop
    v104 = stack_addr.i64 ss13
    v105 = load.i64 notrap v104
    v106 = stack_addr.i64 ss13+8
    v107 = load.i64 notrap v106
    v108 = stack_addr.i64 ss15
    store.i64 notrap v105, v108
    v109 = stack_addr.i64 ss15+8
    store.i64 notrap v107, v109
    jump block14(v45, v680, v689)

block14(v677: i64, v679: i64, v688: i64):
    nop
    v110 = stack_addr.i64 ss15
    nop
    try_call fn11(v110), sig11, block101(ret0, ret1), [ tag0: block102(exn0) ]

block102(v111: i64) cold:
    jump block81(v111)

block101(v112: i64, v113: i64):
    nop
    v114 = stack_addr.i64 ss16
    store.i64 notrap v112, v114
    v115 = stack_addr.i64 ss16+8
    store.i64 notrap v113, v115
    jump block15

block15:
    nop
    v116 = stack_addr.i64 ss16
    v117 = load.i64 notrap v116
    v118 = iconst.i64 4294967295
    v119 = icmp.i64 ugt v117, v118
    brif.i8 v119, block5, block103

block103:
    v120 = ireduce.i32 v117
    br_table v120, block5, [block17, block16]

block16:
    nop
    v121 = stack_addr.i64 ss16+8
    v122 = load.i64 notrap v121
    v123 = stack_addr.i64 ss12
    v124 = stack_addr.i64 ss11
    v125 = iconst.i64 1024
    v126 = imul.i64 v122, v125
    v127 = umulhi.i64 v122, v125
    v128 = iconst.i64 0
    v129 = icmp.i64 ne v127, v128
    brif.i8 v129, block104, block18

block104 cold:
    nop
    v130 = symbol_value.i64 gv3
    nop
    try_call fn12(v130), sig12, block105, [ tag0: block106(exn0) ]

block106(v131: i64) cold:
    jump block81(v131)

block105:
    nop
    trap user1

block17:
    nop
    v132 = iconst.i8 0
    v133 = iconst.i64 992
    v134 = stack_addr.i64 ss20
    v135 = uextend.i32 v132
    v136 = call fn13(v134, v135, v133)
    v137 = stack_addr.i64 ss12
    nop
    try_call fn14(v137), sig14, block107(ret0, ret1), [ tag0: block108(exn0) ]

block108(v138: i64) cold:
    jump block81(v138)

block107(v139: i64, v140: i64):
    nop
    jump block23

block18:
    nop
    v142 = stack_addr.i64 ss18
    store.i64 notrap v126, v142
    v144 = symbol_value.i64 gv4
    v145 = stack_addr.i64 ss18
    v146 = load.i64 notrap v145
    nop
    try_call fn15(v124, v146, v144), sig15, block109(ret0, ret1), [ tag0: block110(exn0) ]

block110(v147: i64) cold:
    jump block81(v147)

block109(v148: i64, v149: i64):
    nop
    jump block19

block19:
    nop
    v150 = iconst.i64 1024
    v151 = stack_addr.i64 ss19
    store.i64 notrap v150, v151
    v154 = symbol_value.i64 gv5
    v155 = stack_addr.i64 ss19
    v156 = load.i64 notrap v155
    nop
    try_call fn16(v148, v149, v156, v154), sig16, block111(ret0, ret1), [ tag0: block112(exn0) ]

block112(v157: i64) cold:
    jump block81(v157)

block111(v158: i64, v159: i64):
    nop
    jump block20

block20:
    nop
    nop
    try_call fn17(v158, v159), sig17, block113(ret0), [ tag0: block114(exn0) ]

block114(v162: i64) cold:
    jump block81(v162)

block113(v163: i64):
    nop
    v164 = stack_addr.i64 ss17
    store.i64 notrap v163, v164
    jump block21

block21:
    nop
    v165 = symbol_value.i64 gv6
    v166 = stack_addr.i64 ss17
    v167 = load.i64 notrap v166
    nop
    try_call fn18(v167, v165), sig18, block115(ret0), [ tag0: block116(exn0) ]

block116(v168: i64) cold:
    jump block81(v168)

block115(v169: i64):
    nop
    jump block22

block22:
    nop
    v172 = symbol_value.i64 gv7
    nop
    try_call fn19(v123, v169, v172), sig19, block117, [ tag0: block118(exn0) ]

block118(v173: i64) cold:
    jump block81(v173)

block117:
    nop
    jump block84

block23:
    nop
    v174 = symbol_value.i64 gv8
    v175 = iconst.i8 0
    v176 = stack_addr.i64 ss21
    store.i8 notrap v175, v176
    v177 = stack_addr.i64 ss20
    v178 = iconst.i64 992
    v182 = iconst.i8 16
    v183 = iconst.i8 1
    v184 = iconst.i8 2
    v185 = stack_addr.i64 ss21
    v186 = load.i8 notrap v185
    nop
    try_call fn20(v139, v140, v174, v677, v186, v182, v183, v184, v177, v178), sig20, block119, [ tag0: block120(exn0) ]

block120(v187: i64) cold:
    jump block81(v187)

block119:
    nop
    jump block24

block24:
    nop
    v188 = iconst.i8 0
    v189 = iconst.i64 992
    v190 = stack_addr.i64 ss22
    v191 = uextend.i32 v188
    v192 = call fn21(v190, v191, v189)
    v193 = stack_addr.i64 ss12
    nop
    try_call fn22(v193), sig22, block121(ret0, ret1), [ tag0: block122(exn0) ]

block122(v194: i64) cold:
    jump block81(v194)

block121(v195: i64, v196: i64):
    nop
    jump block25

block25:
    nop
    v199 = symbol_value.i64 gv9
    nop
    try_call fn23(v195, v196, v199), sig23, block123(ret0, ret1), [ tag0: block124(exn0) ]

block124(v200: i64) cold:
    jump block81(v200)

block123(v201: i64, v202: i64):
    nop
    jump block26

block26:
    nop
    v203 = symbol_value.i64 gv10
    v204 = iconst.i8 0
    v205 = stack_addr.i64 ss23
    store.i8 notrap v204, v205
    v206 = stack_addr.i64 ss22
    v207 = iconst.i64 992
    v212 = iconst.i8 16
    v213 = iconst.i8 1
    v214 = iconst.i8 2
    nop
    v215 = stack_addr.i64 ss23
    v216 = load.i8 notrap v215
    nop
    try_call_indirect v679(v201, v202, v203, v677, v216, v212, v213, v214, v206, v207), sig24, block125, [ tag0: block126(exn0) ]

block126(v217: i64) cold:
    jump block81(v217)

block125:
    nop
    jump block27

block27:
    nop
    v218 = iconst.i64 0
    v219 = stack_addr.i64 ss25
    store.i64 notrap v218, v219
    v220 = iconst.i64 31
    v221 = stack_addr.i64 ss25+8
    store.i64 notrap v220, v221
    v222 = stack_addr.i64 ss25
    v223 = load.i64 notrap v222
    v224 = stack_addr.i64 ss25+8
    v225 = load.i64 notrap v224
    nop
    try_call fn24(v223, v225), sig25, block127(ret0, ret1), [ tag0: block128(exn0) ]

block128(v226: i64) cold:
    jump block81(v226)

block127(v227: i64, v228: i64):
    nop
    v229 = stack_addr.i64 ss24
    store.i64 notrap v227, v229
    v230 = stack_addr.i64 ss24+8
    store.i64 notrap v228, v230
    jump block28

block28:
    nop
    v231 = stack_addr.i64 ss24
    v232 = load.i64 notrap v231
    v233 = stack_addr.i64 ss24+8
    v234 = load.i64 notrap v233
    v235 = stack_addr.i64 ss26
    store.i64 notrap v232, v235
    v236 = stack_addr.i64 ss26+8
    store.i64 notrap v234, v236
    jump block29

block29:
    nop
    v237 = stack_addr.i64 ss26
    nop
    try_call fn25(v237), sig26, block129(ret0, ret1), [ tag0: block130(exn0) ]

block130(v238: i64) cold:
    jump block81(v238)

block129(v239: i64, v240: i64):
    nop
    v241 = stack_addr.i64 ss27
    store.i64 notrap v239, v241
    v242 = stack_addr.i64 ss27+8
    store.i64 notrap v240, v242
    jump block30

block30:
    nop
    v243 = stack_addr.i64 ss27
    v244 = load.i64 notrap v243
    v245 = iconst.i64 4294967295
    v246 = icmp.i64 ugt v244, v245
    brif.i8 v246, block5, block131

block131:
    v247 = ireduce.i32 v244
    br_table v247, block5, [block32, block31]

block31:
    nop
    v248 = stack_addr.i64 ss27+8
    v249 = load.i64 notrap v248
    v250 = stack_addr.i64 ss28
    store.i64 notrap v249, v250
    v251 = stack_addr.i64 ss28
    v252 = stack_addr.i64 ss32
    store.i64 notrap v251, v252
    v253 = stack_addr.i64 ss32
    v254 = symbol_value.i64 gv11
    v255 = stack_addr.i64 ss31
    store.i64 notrap v253, v255
    v256 = stack_addr.i64 ss31+8
    store.i64 notrap v254, v256
    v257 = stack_addr.i64 ss31
    v258 = stack_addr.i64 ss30
    store.i64 notrap v257, v258
    v259 = stack_addr.i64 ss30
    v260 = load.i64 notrap v259
    v261 = stack_addr.i64 ss34
    nop
    try_call fn26(v261, v260), sig27, block132, [ tag0: block133(exn0) ]

block133(v262: i64) cold:
    jump block81(v262)

block132:
    nop
    jump block33

block32:
    nop
    v263 = symbol_value.i64 gv12
    v264 = stack_addr.i64 ss43
    nop
    try_call fn27(v264, v263), sig28, block134, [ tag0: block135(exn0) ]

block135(v265: i64) cold:
    jump block81(v265)

block134:
    nop
    jump block44

block33:
    nop
    v266 = iconst.i64 0
    v267 = iconst.i64 16
    v268 = imul.i64 v266, v267
    v269 = stack_addr.i64 ss33
    v270 = iadd.i64 v269, v268
    v271 = stack_addr.i64 ss34
    v272 = load.i64 notrap aligned v271
    v273 = load.i64 notrap aligned v271+8
    store.i64 notrap aligned v272, v270
    store.i64 notrap aligned v273, v270+8
    v274 = symbol_value.i64 gv13
    v275 = stack_addr.i64 ss33
    nop
    try_call fn28(v274, v275), sig29, block136(ret0, ret1), [ tag0: block137(exn0) ]

block137(v276: i64) cold:
    jump block81(v276)

block136(v277: i64, v278: i64):
    nop
    v279 = stack_addr.i64 ss29
    store.i64 notrap v277, v279
    v280 = stack_addr.i64 ss29+8
    store.i64 notrap v278, v280
    jump block34

block34:
    nop
    v281 = stack_addr.i64 ss29
    v282 = load.i64 notrap v281
    v283 = stack_addr.i64 ss29+8
    v284 = load.i64 notrap v283
    nop
    try_call fn29(v282, v284), sig30, block138, [ tag0: block139(exn0) ]

block139(v285: i64) cold:
    jump block81(v285)

block138:
    nop
    jump block35

block35:
    nop
    v286 = stack_addr.i64 ss20
    v288 = iconst.i64 32
    v289 = imul.i64 v249, v288
    v290 = umulhi.i64 v249, v288
    v291 = iconst.i64 0
    v292 = icmp.i64 ne v290, v291
    brif.i8 v292, block140, block36

block140 cold:
    nop
    v293 = symbol_value.i64 gv14
    nop
    try_call fn30(v293), sig31, block141, [ tag0: block142(exn0) ]

block142(v294: i64) cold:
    jump block81(v294)

block141:
    nop
    trap user1

block36:
    nop
    v296 = stack_addr.i64 ss36
    store.i64 notrap v289, v296
    v298 = symbol_value.i64 gv15
    v299 = stack_addr.i64 ss36
    v300 = load.i64 notrap v299
    nop
    try_call fn31(v286, v300, v298), sig32, block143(ret0, ret1), [ tag0: block144(exn0) ]

block144(v301: i64) cold:
    jump block81(v301)

block143(v302: i64, v303: i64):
    nop
    jump block37

block37:
    nop
    v304 = iconst.i64 32
    v305 = stack_addr.i64 ss37
    store.i64 notrap v304, v305
    v308 = symbol_value.i64 gv16
    v309 = stack_addr.i64 ss37
    v310 = load.i64 notrap v309
    nop
    try_call fn32(v302, v303, v310, v308), sig33, block145(ret0, ret1), [ tag0: block146(exn0) ]

block146(v311: i64) cold:
    jump block81(v311)

block145(v312: i64, v313: i64):
    nop
    jump block38

block38:
    nop
    v316 = stack_addr.i64 ss35
    store.i64 notrap v312, v316
    v317 = stack_addr.i64 ss35+8
    store.i64 notrap v313, v317
    v318 = stack_addr.i64 ss35
    v319 = stack_addr.i64 ss22
    v321 = iconst.i64 32
    v322 = imul.i64 v249, v321
    v323 = umulhi.i64 v249, v321
    v324 = iconst.i64 0
    v325 = icmp.i64 ne v323, v324
    brif.i8 v325, block147, block39

block147 cold:
    nop
    v326 = symbol_value.i64 gv17
    nop
    try_call fn33(v326), sig34, block148, [ tag0: block149(exn0) ]

block149(v327: i64) cold:
    jump block81(v327)

block148:
    nop
    trap user1

block39:
    nop
    v329 = stack_addr.i64 ss39
    store.i64 notrap v322, v329
    v331 = symbol_value.i64 gv18
    v332 = stack_addr.i64 ss39
    v333 = load.i64 notrap v332
    nop
    try_call fn34(v319, v333, v331), sig35, block150(ret0, ret1), [ tag0: block151(exn0) ]

block151(v334: i64) cold:
    jump block81(v334)

block150(v335: i64, v336: i64):
    nop
    jump block40

block40:
    nop
    v337 = iconst.i64 32
    v338 = stack_addr.i64 ss40
    store.i64 notrap v337, v338
    v341 = symbol_value.i64 gv19
    v342 = stack_addr.i64 ss40
    v343 = load.i64 notrap v342
    nop
    try_call fn35(v335, v336, v343, v341), sig36, block152(ret0, ret1), [ tag0: block153(exn0) ]

block153(v344: i64) cold:
    jump block81(v344)

block152(v345: i64, v346: i64):
    nop
    jump block41

block41:
    nop
    v349 = stack_addr.i64 ss38
    store.i64 notrap v345, v349
    v350 = stack_addr.i64 ss38+8
    store.i64 notrap v346, v350
    v351 = stack_addr.i64 ss38
    nop
    try_call fn36(v318, v351), sig37, block154(ret0), [ tag0: block155(exn0) ]

block155(v353: i64) cold:
    jump block81(v353)

block154(v354: i8):
    nop
    jump block42

block42:
    nop
    brif.i8 v354, block29, block43

block43 cold:
    nop
    v356 = iconst.i8 0
    v357 = stack_addr.i64 ss41
    store.i8 notrap v356, v357
    v358 = iconst.i64 0
    v359 = stack_addr.i64 ss42
    store.i64 notrap v358, v359
    v362 = symbol_value.i64 gv20
    v363 = stack_addr.i64 ss41
    v364 = load.i8 notrap v363
    v365 = stack_addr.i64 ss42
    v366 = load.i64 notrap v365
    v367 = stack_addr.i64 ss42+8
    v368 = load.i64 notrap v367
    nop
    try_call fn37(v364, v318, v351, v366, v368, v362), sig38, block156, [ tag0: block157(exn0) ]

block157(v369: i64) cold:
    jump block81(v369)

block156:
    nop
    trap user1

block44:
    nop
    v370 = iconst.i64 0
    v371 = stack_addr.i64 ss45
    store.i64 notrap v370, v371
    v372 = iconst.i64 31
    v373 = stack_addr.i64 ss45+8
    store.i64 notrap v372, v373
    v374 = stack_addr.i64 ss45
    v375 = load.i64 notrap v374
    v376 = stack_addr.i64 ss45+8
    v377 = load.i64 notrap v376
    nop
    try_call fn38(v375, v377), sig39, block158(ret0, ret1), [ tag0: block159(exn0) ]

block159(v378: i64) cold:
    jump block80(v378)

block158(v379: i64, v380: i64):
    nop
    v381 = stack_addr.i64 ss44
    store.i64 notrap v379, v381
    v382 = stack_addr.i64 ss44+8
    store.i64 notrap v380, v382
    jump block45

block45:
    nop
    v383 = stack_addr.i64 ss44
    v384 = load.i64 notrap v383
    v385 = stack_addr.i64 ss44+8
    v386 = load.i64 notrap v385
    v387 = stack_addr.i64 ss46
    store.i64 notrap v384, v387
    v388 = stack_addr.i64 ss46+8
    store.i64 notrap v386, v388
    jump block46(v677, v688, v679)

block46(v683: i64, v686: i64, v694: i64):
    nop
    v389 = stack_addr.i64 ss46
    nop
    try_call fn39(v389), sig40, block160(ret0, ret1), [ tag0: block161(exn0) ]

block161(v390: i64) cold:
    jump block80(v390)

block160(v391: i64, v392: i64):
    nop
    v393 = stack_addr.i64 ss47
    store.i64 notrap v391, v393
    v394 = stack_addr.i64 ss47+8
    store.i64 notrap v392, v394
    jump block47

block47:
    nop
    v395 = stack_addr.i64 ss47
    v396 = load.i64 notrap v395
    v397 = iconst.i64 4294967295
    v398 = icmp.i64 ugt v396, v397
    brif.i8 v398, block5, block162

block162:
    v399 = ireduce.i32 v396
    br_table v399, block5, [block49, block48]

block48:
    nop
    v400 = stack_addr.i64 ss47+8
    v401 = load.i64 notrap v400
    v402 = stack_addr.i64 ss43
    v403 = stack_addr.i64 ss11
    v404 = iconst.i64 2
    v405 = imul.i64 v401, v404
    v406 = umulhi.i64 v401, v404
    v407 = iconst.i64 0
    v408 = icmp.i64 ne v406, v407
    brif.i8 v408, block163, block50

block163 cold:
    nop
    v409 = symbol_value.i64 gv21
    nop
    try_call fn40(v409), sig41, block164, [ tag0: block165(exn0) ]

block165(v410: i64) cold:
    jump block80(v410)

block164:
    nop
    trap user1

block49:
    nop
    v411 = iconst.i8 0
    v412 = iconst.i64 992
    v413 = stack_addr.i64 ss51
    v414 = uextend.i32 v411
    v415 = call fn41(v413, v414, v412)
    v416 = stack_addr.i64 ss43
    nop
    try_call fn42(v416), sig43, block166(ret0, ret1), [ tag0: block167(exn0) ]

block167(v417: i64) cold:
    jump block80(v417)

block166(v418: i64, v419: i64):
    nop
    jump block57

block50:
    nop
    v421 = iconst.i64 32
    v422 = imul.i64 v405, v421
    v423 = umulhi.i64 v405, v421
    v424 = iconst.i64 0
    v425 = icmp.i64 ne v423, v424
    brif.i8 v425, block168, block51

block168 cold:
    nop
    v426 = symbol_value.i64 gv22
    nop
    try_call fn43(v426), sig44, block169, [ tag0: block170(exn0) ]

block170(v427: i64) cold:
    jump block80(v427)

block169:
    nop
    trap user1

block51:
    nop
    v429 = stack_addr.i64 ss49
    store.i64 notrap v422, v429
    v431 = symbol_value.i64 gv23
    v432 = stack_addr.i64 ss49
    v433 = load.i64 notrap v432
    nop
    try_call fn44(v403, v433, v431), sig45, block171(ret0, ret1), [ tag0: block172(exn0) ]

block172(v434: i64) cold:
    jump block80(v434)

block171(v435: i64, v436: i64):
    nop
    jump block52

block52:
    nop
    v437 = iconst.i64 2
    v438 = iconst.i64 32
    v439 = imul.i64 v437, v438
    v440 = umulhi.i64 v437, v438
    v441 = iconst.i64 0
    v442 = icmp.i64 ne v440, v441
    brif.i8 v442, block173, block53

block173 cold:
    nop
    v443 = symbol_value.i64 gv24
    nop
    try_call fn45(v443), sig46, block174, [ tag0: block175(exn0) ]

block175(v444: i64) cold:
    jump block80(v444)

block174:
    nop
    trap user1

block53:
    nop
    v446 = stack_addr.i64 ss50
    store.i64 notrap v439, v446
    v449 = symbol_value.i64 gv25
    v450 = stack_addr.i64 ss50
    v451 = load.i64 notrap v450
    nop
    try_call fn46(v435, v436, v451, v449), sig47, block176(ret0, ret1), [ tag0: block177(exn0) ]

block177(v452: i64) cold:
    jump block80(v452)

block176(v453: i64, v454: i64):
    nop
    jump block54

block54:
    nop
    nop
    try_call fn47(v453, v454), sig48, block178(ret0), [ tag0: block179(exn0) ]

block179(v457: i64) cold:
    jump block80(v457)

block178(v458: i64):
    nop
    v459 = stack_addr.i64 ss48
    store.i64 notrap v458, v459
    jump block55

block55:
    nop
    v460 = symbol_value.i64 gv26
    v461 = stack_addr.i64 ss48
    v462 = load.i64 notrap v461
    nop
    try_call fn48(v462, v460), sig49, block180(ret0), [ tag0: block181(exn0) ]

block181(v463: i64) cold:
    jump block80(v463)

block180(v464: i64):
    nop
    jump block56

block56:
    nop
    v467 = symbol_value.i64 gv27
    nop
    try_call fn49(v402, v464, v467), sig50, block182, [ tag0: block183(exn0) ]

block183(v468: i64) cold:
    jump block80(v468)

block182:
    nop
    jump block85

block57:
    nop
    v469 = symbol_value.i64 gv28
    v470 = iconst.i8 1
    v471 = stack_addr.i64 ss52
    store.i8 notrap v470, v471
    v472 = iconst.i8 16
    v473 = iconst.i8 4
    v474 = bor.i8 v472, v473
    v475 = stack_addr.i64 ss51
    v476 = iconst.i64 992
    v480 = iconst.i8 0
    v481 = iconst.i8 0
    v482 = stack_addr.i64 ss52
    v483 = load.i8 notrap v482
    nop
    try_call fn50(v418, v419, v469, v683, v483, v474, v480, v481, v475, v476), sig51, block184, [ tag0: block185(exn0) ]

block185(v484: i64) cold:
    jump block80(v484)

block184:
    nop
    jump block58

block58:
    nop
    v485 = iconst.i8 0
    v486 = iconst.i64 992
    v487 = stack_addr.i64 ss53
    v488 = uextend.i32 v485
    v489 = call fn51(v487, v488, v486)
    v490 = stack_addr.i64 ss43
    nop
    try_call fn52(v490), sig53, block186(ret0, ret1), [ tag0: block187(exn0) ]

block187(v491: i64) cold:
    jump block80(v491)

block186(v492: i64, v493: i64):
    nop
    jump block59

block59:
    nop
    v496 = symbol_value.i64 gv29
    nop
    try_call fn53(v492, v493, v496), sig54, block188(ret0, ret1), [ tag0: block189(exn0) ]

block189(v497: i64) cold:
    jump block80(v497)

block188(v498: i64, v499: i64):
    nop
    jump block60

block60:
    nop
    v500 = symbol_value.i64 gv30
    v501 = iconst.i8 1
    v502 = stack_addr.i64 ss54
    store.i8 notrap v501, v502
    v503 = iconst.i8 16
    v504 = iconst.i8 4
    v505 = bor.i8 v503, v504
    v506 = stack_addr.i64 ss53
    v507 = iconst.i64 992
    v512 = iconst.i8 0
    v513 = iconst.i8 0
    nop
    v514 = stack_addr.i64 ss54
    v515 = load.i8 notrap v514
    nop
    try_call_indirect v686(v498, v499, v500, v683, v515, v505, v512, v513, v506, v507), sig55, block190, [ tag0: block191(exn0) ]

block191(v516: i64) cold:
    jump block80(v516)

block190:
    nop
    jump block61

block61:
    nop
    v517 = iconst.i64 0
    v518 = stack_addr.i64 ss56
    store.i64 notrap v517, v518
    v519 = iconst.i64 31
    v520 = stack_addr.i64 ss56+8
    store.i64 notrap v519, v520
    v521 = stack_addr.i64 ss56
    v522 = load.i64 notrap v521
    v523 = stack_addr.i64 ss56+8
    v524 = load.i64 notrap v523
    nop
    try_call fn54(v522, v524), sig56, block192(ret0, ret1), [ tag0: block193(exn0) ]

block193(v525: i64) cold:
    jump block80(v525)

block192(v526: i64, v527: i64):
    nop
    v528 = stack_addr.i64 ss55
    store.i64 notrap v526, v528
    v529 = stack_addr.i64 ss55+8
    store.i64 notrap v527, v529
    jump block62

block62:
    nop
    v530 = stack_addr.i64 ss55
    v531 = load.i64 notrap v530
    v532 = stack_addr.i64 ss55+8
    v533 = load.i64 notrap v532
    v534 = stack_addr.i64 ss57
    store.i64 notrap v531, v534
    v535 = stack_addr.i64 ss57+8
    store.i64 notrap v533, v535
    jump block63

block63:
    nop
    v536 = stack_addr.i64 ss57
    nop
    try_call fn55(v536), sig57, block194(ret0, ret1), [ tag0: block195(exn0) ]

block195(v537: i64) cold:
    jump block80(v537)

block194(v538: i64, v539: i64):
    nop
    v540 = stack_addr.i64 ss58
    store.i64 notrap v538, v540
    v541 = stack_addr.i64 ss58+8
    store.i64 notrap v539, v541
    jump block64

block64:
    nop
    v542 = stack_addr.i64 ss58
    v543 = load.i64 notrap v542
    v544 = iconst.i64 4294967295
    v545 = icmp.i64 ugt v543, v544
    brif.i8 v545, block5, block196

block196:
    v546 = ireduce.i32 v543
    br_table v546, block5, [block66, block65]

block65:
    nop
    v547 = stack_addr.i64 ss58+8
    v548 = load.i64 notrap v547
    v549 = stack_addr.i64 ss59
    store.i64 notrap v548, v549
    v550 = stack_addr.i64 ss59
    v551 = stack_addr.i64 ss63
    store.i64 notrap v550, v551
    v552 = stack_addr.i64 ss63
    v553 = symbol_value.i64 gv31
    v554 = stack_addr.i64 ss62
    store.i64 notrap v552, v554
    v555 = stack_addr.i64 ss62+8
    store.i64 notrap v553, v555
    v556 = stack_addr.i64 ss62
    v557 = stack_addr.i64 ss61
    store.i64 notrap v556, v557
    v558 = stack_addr.i64 ss61
    v559 = load.i64 notrap v558
    v560 = stack_addr.i64 ss65
    nop
    try_call fn56(v560, v559), sig58, block197, [ tag0: block198(exn0) ]

block198(v561: i64) cold:
    jump block80(v561)

block197:
    nop
    jump block67

block66:
    nop
    v562 = stack_addr.i64 ss43
    try_call fn57(v562), sig59, block78, [ tag0: block200(exn0) ]

block200(v563: i64) cold:
    jump block81(v563)

block67:
    nop
    v564 = iconst.i64 0
    v565 = iconst.i64 16
    v566 = imul.i64 v564, v565
    v567 = stack_addr.i64 ss64
    v568 = iadd.i64 v567, v566
    v569 = stack_addr.i64 ss65
    v570 = load.i64 notrap aligned v569
    v571 = load.i64 notrap aligned v569+8
    store.i64 notrap aligned v570, v568
    store.i64 notrap aligned v571, v568+8
    v572 = symbol_value.i64 gv32
    v573 = stack_addr.i64 ss64
    nop
    try_call fn58(v572, v573), sig60, block201(ret0, ret1), [ tag0: block202(exn0) ]

block202(v574: i64) cold:
    jump block80(v574)

block201(v575: i64, v576: i64):
    nop
    v577 = stack_addr.i64 ss60
    store.i64 notrap v575, v577
    v578 = stack_addr.i64 ss60+8
    store.i64 notrap v576, v578
    jump block68

block68:
    nop
    v579 = stack_addr.i64 ss60
    v580 = load.i64 notrap v579
    v581 = stack_addr.i64 ss60+8
    v582 = load.i64 notrap v581
    nop
    try_call fn59(v580, v582), sig61, block203, [ tag0: block204(exn0) ]

block204(v583: i64) cold:
    jump block80(v583)

block203:
    nop
    jump block69

block69:
    nop
    v584 = stack_addr.i64 ss51
    v586 = iconst.i64 32
    v587 = imul.i64 v548, v586
    v588 = umulhi.i64 v548, v586
    v589 = iconst.i64 0
    v590 = icmp.i64 ne v588, v589
    brif.i8 v590, block205, block70

block205 cold:
    nop
    v591 = symbol_value.i64 gv33
    nop
    try_call fn60(v591), sig62, block206, [ tag0: block207(exn0) ]

block207(v592: i64) cold:
    jump block80(v592)

block206:
    nop
    trap user1

block70:
    nop
    v594 = stack_addr.i64 ss67
    store.i64 notrap v587, v594
    v596 = symbol_value.i64 gv34
    v597 = stack_addr.i64 ss67
    v598 = load.i64 notrap v597
    nop
    try_call fn61(v584, v598, v596), sig63, block208(ret0, ret1), [ tag0: block209(exn0) ]

block209(v599: i64) cold:
    jump block80(v599)

block208(v600: i64, v601: i64):
    nop
    jump block71

block71:
    nop
    v602 = iconst.i64 32
    v603 = stack_addr.i64 ss68
    store.i64 notrap v602, v603
    v606 = symbol_value.i64 gv35
    v607 = stack_addr.i64 ss68
    v608 = load.i64 notrap v607
    nop
    try_call fn62(v600, v601, v608, v606), sig64, block210(ret0, ret1), [ tag0: block211(exn0) ]

block211(v609: i64) cold:
    jump block80(v609)

block210(v610: i64, v611: i64):
    nop
    jump block72

block72:
    nop
    v614 = stack_addr.i64 ss66
    store.i64 notrap v610, v614
    v615 = stack_addr.i64 ss66+8
    store.i64 notrap v611, v615
    v616 = stack_addr.i64 ss66
    v617 = stack_addr.i64 ss53
    v619 = iconst.i64 32
    v620 = imul.i64 v548, v619
    v621 = umulhi.i64 v548, v619
    v622 = iconst.i64 0
    v623 = icmp.i64 ne v621, v622
    brif.i8 v623, block212, block73

block212 cold:
    nop
    v624 = symbol_value.i64 gv36
    nop
    try_call fn63(v624), sig65, block213, [ tag0: block214(exn0) ]

block214(v625: i64) cold:
    jump block80(v625)

block213:
    nop
    trap user1

block73:
    nop
    v627 = stack_addr.i64 ss70
    store.i64 notrap v620, v627
    v629 = symbol_value.i64 gv37
    v630 = stack_addr.i64 ss70
    v631 = load.i64 notrap v630
    nop
    try_call fn64(v617, v631, v629), sig66, block215(ret0, ret1), [ tag0: block216(exn0) ]

block216(v632: i64) cold:
    jump block80(v632)

block215(v633: i64, v634: i64):
    nop
    jump block74

block74:
    nop
    v635 = iconst.i64 32
    v636 = stack_addr.i64 ss71
    store.i64 notrap v635, v636
    v639 = symbol_value.i64 gv38
    v640 = stack_addr.i64 ss71
    v641 = load.i64 notrap v640
    nop
    try_call fn65(v633, v634, v641, v639), sig67, block217(ret0, ret1), [ tag0: block218(exn0) ]

block218(v642: i64) cold:
    jump block80(v642)

block217(v643: i64, v644: i64):
    nop
    jump block75

block75:
    nop
    v647 = stack_addr.i64 ss69
    store.i64 notrap v643, v647
    v648 = stack_addr.i64 ss69+8
    store.i64 notrap v644, v648
    v649 = stack_addr.i64 ss69
    nop
    try_call fn66(v616, v649), sig68, block219(ret0), [ tag0: block220(exn0) ]

block220(v651: i64) cold:
    jump block80(v651)

block219(v652: i8):
    nop
    jump block76

block76:
    nop
    brif.i8 v652, block63, block77

block77 cold:
    nop
    v654 = iconst.i8 0
    v655 = stack_addr.i64 ss72
    store.i8 notrap v654, v655
    v656 = iconst.i64 0
    v657 = stack_addr.i64 ss73
    store.i64 notrap v656, v657
    v660 = symbol_value.i64 gv39
    v661 = stack_addr.i64 ss72
    v662 = load.i8 notrap v661
    v663 = stack_addr.i64 ss73
    v664 = load.i64 notrap v663
    v665 = stack_addr.i64 ss73+8
    v666 = load.i64 notrap v665
    nop
    try_call fn67(v662, v616, v649, v664, v666, v660), sig69, block221, [ tag0: block222(exn0) ]

block222(v667: i64) cold:
    jump block80(v667)

block221:
    nop
    trap user1

block78:
    nop
    v668 = stack_addr.i64 ss12
    try_call fn68(v668), sig70, block3(v694, v686), [ tag0: block224(exn0) ]

block224(v669: i64) cold:
    jump block82(v669)

block79:
    nop
    return

block80(v700: i64) cold:
    nop
    v670 = stack_addr.i64 ss43
    try_call fn69(v670), sig71, block81(v700), [ tag0: block226(exn0) ]

block226(v671: i64) cold:
    nop
    call fn70()
    trap user1

block81(v699: i64) cold:
    nop
    v672 = stack_addr.i64 ss12
    try_call fn71(v672), sig73, block82(v699), [ tag0: block228(exn0) ]

block228(v673: i64) cold:
    nop
    call fn72()
    trap user1

block82(v698: i64) cold:
    nop
    v674 = stack_addr.i64 ss2
    try_call fn73(v674), sig75, block83, [ tag0: block230(exn0) ]

block230(v675: i64) cold:
    nop
    call fn74()
    trap user1

block83 cold:
    nop
    call fn75(v698)
    trap user1

block84:
    nop
    jump block14(v677, v679, v688)

block85:
    nop
    jump block46(v683, v686, v694)
}
"

/-- blake3's `neon::hash_many::<1024>` (ten parameters, two on the stack). -/
def srcHm1024 : String := "set regalloc_algorithm=backtracking
set opt_level=none
set tls_model=elf_gd
set stack_switch_model=none
set libcall_call_conv=isa_default
set probestack_size_log2=12
set probestack_strategy=inline
set bb_padding_log2_minus_one=0
set log2_min_function_alignment=0
set regalloc_checker=0
set regalloc_verbose_logs=0
set enable_alias_analysis=1
set enable_verifier=0
set is_pic=1
set use_colocated_libcalls=0
set enable_nan_canonicalization=0
set enable_pinned_reg=0
set enable_llvm_abi_extensions=1
set enable_multi_ret_implicit_sret=0
set unwind_info=1
set preserve_frame_pointers=1
set machine_code_cfg_info=0
set enable_probestack=1
set enable_heap_access_spectre_mitigation=1
set enable_table_access_spectre_mitigation=1
set enable_incremental_compilation_cache_checks=0
set enable_compact_unwind_abi=0
target aarch64 has_lse=0 has_pauth=0 has_fp16=0 has_dotprod=0 has_i8mm=0 sign_return_address_all=0 sign_return_address=0 sign_return_address_with_bkey=0 use_bti=0 use_csdb=0

function %_RNxC6blake312HeeNT2KrHqJT(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v {
    ss0 = explicit_slot 1
    ss1 = explicit_slot 16, align = 8
    gv0 = symbol colocated %c_Ldata4df
    gv1 = symbol colocated %c_Ldata4e0
    gv2 = symbol colocated %c_Ldata4e1
    gv3 = symbol colocated %c_Ldata4e2
    sig0 = (i64) system_v
    sig1 = (i64, i64) -> i64 system_v
    sig2 = (i64, i64, i64) system_v
    sig3 = (i64) system_v
    sig4 = (i64, i64) -> i64 system_v
    sig5 = (i64) -> i8 uext system_v
    sig6 = (i64, i64) -> i64 system_v
    sig7 = (i64, i64, i64, i64, i64, i8, i8, i8, i8, i64) system_v
    fn0 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn1 = colocated %_RNxC6blake312HdvbEaF1pwHv(i64, i64) -> i64 system_v
    fn2 = %_RNvNtCsazjiGSRkgVH_4core9panicking5panic(i64, i64, i64) system_v
    fn3 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const23panic_const_div_by_zero(i64) system_v
    fn4 = colocated %_RNxC6blake312HftWUMpTfYAQ(i64, i64) -> i64 system_v
    fn5 = colocated %_RNxC6blake312HdePUvGnBtqk(i64) -> i8 uext system_v
    fn6 = colocated %_RNxC6blake312Hj9nWdGqdw6I(i64, i64) -> i64 system_v
    fn7 = %blake3_hash_many_neon(i64, i64, i64, i64, i64, i8, i8, i8, i8, i64) system_v

block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i8, v5: i8, v6: i8, v7: i8, v8: i64, v9: i64):
    nop
    v10 = stack_addr.i64 ss0
    store.i8 notrap v4, v10
    v11 = stack_addr.i64 ss1
    store.i64 notrap v8, v11
    v12 = stack_addr.i64 ss1+8
    store.i64 notrap v9, v12
    jump block1

block1:
    nop
    v13 = stack_addr.i64 ss1
    v14 = load.i64 notrap v13
    v15 = stack_addr.i64 ss1+8
    v16 = load.i64 notrap v15
    v19 = iconst.i64 32
    v20 = imul.i64 v1, v19
    v21 = umulhi.i64 v1, v19
    v22 = iconst.i64 0
    v23 = icmp.i64 ne v21, v22
    brif.i8 v23, block11, block2

block11 cold:
    nop
    v24 = symbol_value.i64 gv0
    nop
    call fn0(v24)
    trap user1

block2:
    nop
    v27 = icmp.i64 uge v16, v20
    brif.i8 v27, block3, block4

block3:
    nop
    nop
    v30 = call fn1(v0, v1)
    jump block5

block4 cold:
    nop
    v31 = symbol_value.i64 gv1
    v32 = iconst.i64 53
    v33 = symbol_value.i64 gv2
    nop
    call fn2(v31, v32, v33)
    trap user1

block5:
    nop
    v37 = iconst.i64 64
    v38 = iconst.i64 0
    v39 = icmp.i64 eq v37, v38
    brif.i8 v39, block12, block6

block12 cold:
    nop
    v40 = symbol_value.i64 gv3
    nop
    call fn3(v40)
    trap user1

block6:
    nop
    v41 = iconst.i64 1024
    v42 = iconst.i64 64
    v43 = udiv.i64 v41, v42
    v45 = iconst.i64 8
    nop
    v46 = call fn4(v2, v45)
    jump block7

block7:
    nop
    v47 = stack_addr.i64 ss0
    nop
    v48 = call fn5(v47)
    jump block8

block8:
    nop
    v49 = stack_addr.i64 ss1
    v50 = load.i64 notrap v49
    v51 = stack_addr.i64 ss1+8
    v52 = load.i64 notrap v51
    nop
    v53 = call fn6(v50, v52)
    jump block9

block9:
    nop
    nop
    call fn7(v30, v1, v43, v46, v3, v48, v5, v6, v7, v53)
    jump block10

block10:
    nop
    return
}
"

/-- blake3's `neon::hash_many::<64>` (ten parameters, two on the stack). -/
def srcHm64 : String := "set regalloc_algorithm=backtracking
set opt_level=none
set tls_model=elf_gd
set stack_switch_model=none
set libcall_call_conv=isa_default
set probestack_size_log2=12
set probestack_strategy=inline
set bb_padding_log2_minus_one=0
set log2_min_function_alignment=0
set regalloc_checker=0
set regalloc_verbose_logs=0
set enable_alias_analysis=1
set enable_verifier=0
set is_pic=1
set use_colocated_libcalls=0
set enable_nan_canonicalization=0
set enable_pinned_reg=0
set enable_llvm_abi_extensions=1
set enable_multi_ret_implicit_sret=0
set unwind_info=1
set preserve_frame_pointers=1
set machine_code_cfg_info=0
set enable_probestack=1
set enable_heap_access_spectre_mitigation=1
set enable_table_access_spectre_mitigation=1
set enable_incremental_compilation_cache_checks=0
set enable_compact_unwind_abi=0
target aarch64 has_lse=0 has_pauth=0 has_fp16=0 has_dotprod=0 has_i8mm=0 sign_return_address_all=0 sign_return_address=0 sign_return_address_with_bkey=0 use_bti=0 use_csdb=0

function %_RNxC6blake312HiBLLRjIXZVt(i64, i64, i64, i64, i8 uext, i8, i8, i8, i64, i64) system_v {
    ss0 = explicit_slot 1
    ss1 = explicit_slot 16, align = 8
    gv0 = symbol colocated %c_Ldata62e
    gv1 = symbol colocated %c_Ldata62f
    gv2 = symbol colocated %c_Ldata630
    gv3 = symbol colocated %c_Ldata631
    sig0 = (i64) system_v
    sig1 = (i64, i64) -> i64 system_v
    sig2 = (i64, i64, i64) system_v
    sig3 = (i64) system_v
    sig4 = (i64, i64) -> i64 system_v
    sig5 = (i64) -> i8 uext system_v
    sig6 = (i64, i64) -> i64 system_v
    sig7 = (i64, i64, i64, i64, i64, i8, i8, i8, i8, i64) system_v
    fn0 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow(i64) system_v
    fn1 = colocated %_RNxC6blake312HjVPoJCdFIOn(i64, i64) -> i64 system_v
    fn2 = %_RNvNtCsazjiGSRkgVH_4core9panicking5panic(i64, i64, i64) system_v
    fn3 = %_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const23panic_const_div_by_zero(i64) system_v
    fn4 = colocated %_RNxC6blake312HftWUMpTfYAQ(i64, i64) -> i64 system_v
    fn5 = colocated %_RNxC6blake312HdePUvGnBtqk(i64) -> i8 uext system_v
    fn6 = colocated %_RNxC6blake312Hj9nWdGqdw6I(i64, i64) -> i64 system_v
    fn7 = %blake3_hash_many_neon(i64, i64, i64, i64, i64, i8, i8, i8, i8, i64) system_v

block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i8, v5: i8, v6: i8, v7: i8, v8: i64, v9: i64):
    nop
    v10 = stack_addr.i64 ss0
    store.i8 notrap v4, v10
    v11 = stack_addr.i64 ss1
    store.i64 notrap v8, v11
    v12 = stack_addr.i64 ss1+8
    store.i64 notrap v9, v12
    jump block1

block1:
    nop
    v13 = stack_addr.i64 ss1
    v14 = load.i64 notrap v13
    v15 = stack_addr.i64 ss1+8
    v16 = load.i64 notrap v15
    v19 = iconst.i64 32
    v20 = imul.i64 v1, v19
    v21 = umulhi.i64 v1, v19
    v22 = iconst.i64 0
    v23 = icmp.i64 ne v21, v22
    brif.i8 v23, block11, block2

block11 cold:
    nop
    v24 = symbol_value.i64 gv0
    nop
    call fn0(v24)
    trap user1

block2:
    nop
    v27 = icmp.i64 uge v16, v20
    brif.i8 v27, block3, block4

block3:
    nop
    nop
    v30 = call fn1(v0, v1)
    jump block5

block4 cold:
    nop
    v31 = symbol_value.i64 gv1
    v32 = iconst.i64 53
    v33 = symbol_value.i64 gv2
    nop
    call fn2(v31, v32, v33)
    trap user1

block5:
    nop
    v37 = iconst.i64 64
    v38 = iconst.i64 0
    v39 = icmp.i64 eq v37, v38
    brif.i8 v39, block12, block6

block12 cold:
    nop
    v40 = symbol_value.i64 gv3
    nop
    call fn3(v40)
    trap user1

block6:
    nop
    v41 = iconst.i64 64
    v42 = iconst.i64 64
    v43 = udiv.i64 v41, v42
    v45 = iconst.i64 8
    nop
    v46 = call fn4(v2, v45)
    jump block7

block7:
    nop
    v47 = stack_addr.i64 ss0
    nop
    v48 = call fn5(v47)
    jump block8

block8:
    nop
    v49 = stack_addr.i64 ss1
    v50 = load.i64 notrap v49
    v51 = stack_addr.i64 ss1+8
    v52 = load.i64 notrap v51
    nop
    v53 = call fn6(v50, v52)
    jump block9

block9:
    nop
    nop
    call fn7(v30, v1, v43, v46, v3, v48, v5, v6, v7, v53)
    jump block10

block10:
    nop
    return
}
"

/-- `lean-link`'s first Stock route. -/
def lower : ProductionLowering := Stock.MemorySinkExt.lowerValidated

/-- The callees and data objects of the four functions outside the program, at outside-code addresses. -/
def outsideSyms : List (String × Nat) := [
    ("_RNvNtCsazjiGSRkgVH_4core9panicking16panic_in_cleanup", 0x100000),
    ("_RNvNtCsazjiGSRkgVH_4core9panicking5panic", 0x100040),
    ("_RNvNtNtCs3MAM2mGmp5g_3std2io5stdio7__eprint", 0x100080),
    ("_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const23panic_const_div_by_zero", 0x1000c0),
    ("_RNvNtNtCsazjiGSRkgVH_4core9panicking11panic_const24panic_const_mul_overflow", 0x100100),
    ("_RNxC14reference_impl12H99FTtfALg8g", 0x100140),
    ("_RNxC14reference_impl12HgoLMxKmGJWz", 0x100180),
    ("_RNxC6blake311HA4ZeKYgQf3", 0x1001c0),
    ("_RNxC6blake311HLn1tSBX4NE", 0x100200),
    ("_RNxC6blake311HS3sBlhazKz", 0x100240),
    ("_RNxC6blake312H3pQnChQbLgi", 0x100280),
    ("_RNxC6blake312H41p3qHzksDw", 0x1002c0),
    ("_RNxC6blake312H4DLTA5Wdg4i", 0x100300),
    ("_RNxC6blake312H5MM9UoqBQcv", 0x100340),
    ("_RNxC6blake312H997n0Aep1ag", 0x100380),
    ("_RNxC6blake312H9QrFcYnGERv", 0x1003c0),
    ("_RNxC6blake312H9hVFF6TNngi", 0x100400),
    ("_RNxC6blake312HacskUxlaXGP", 0x100440),
    ("_RNxC6blake312HbhhSVDQidWG", 0x100480),
    ("_RNxC6blake312HcG30pNX3whX", 0x1004c0),
    ("_RNxC6blake312HcQHPGRnA5HH", 0x100500),
    ("_RNxC6blake312HceSUbHHD5hw", 0x100540),
    ("_RNxC6blake312Hcx3yeYUjxd8", 0x100580),
    ("_RNxC6blake312HdePUvGnBtqk", 0x1005c0),
    ("_RNxC6blake312HdvbEaF1pwHv", 0x100600),
    ("_RNxC6blake312HeYhRER7m3OH", 0x100640),
    ("_RNxC6blake312HfNz21hdIxRz", 0x100680),
    ("_RNxC6blake312HftWUMpTfYAQ", 0x1006c0),
    ("_RNxC6blake312HhHdGWG8hR2p", 0x100700),
    ("_RNxC6blake312HhRmkn4z7WZ7", 0x100740),
    ("_RNxC6blake312HhUw0p7Ae5gg", 0x100780),
    ("_RNxC6blake312HhuyissjLYTg", 0x1007c0),
    ("_RNxC6blake312Hi0KfQPh1YXG", 0x100800),
    ("_RNxC6blake312HiLQI5f1hbPp", 0x100840),
    ("_RNxC6blake312Hj4YkgTlxHdM", 0x100880),
    ("_RNxC6blake312Hj9nWdGqdw6I", 0x1008c0),
    ("_RNxC6blake312HjHDTpVzx1nz", 0x100900),
    ("_RNxC6blake312HjVPoJCdFIOn", 0x100940),
    ("_RNxC6blake312Hk5ne5QUrmpT", 0x100980),
    ("_RNxC6blake312HlyIq1umUHti", 0x1009c0),
    ("_Unwind_Resume", 0x100a00),
    ("blake3_hash_many_neon", 0x100a40),
    ("c_Ldata304", 0x100a80),
    ("c_Ldata305", 0x100ac0),
    ("c_Ldata306", 0x100b00),
    ("c_Ldata307", 0x100b40),
    ("c_Ldata308", 0x100b80),
    ("c_Ldata309", 0x100bc0),
    ("c_Ldata30a", 0x100c00),
    ("c_Ldata30b", 0x100c40),
    ("c_Ldata30c", 0x100c80),
    ("c_Ldata30d", 0x100cc0),
    ("c_Ldata30e", 0x100d00),
    ("c_Ldata30f", 0x100d40),
    ("c_Ldata310", 0x100d80),
    ("c_Ldata311", 0x100dc0),
    ("c_Ldata312", 0x100e00),
    ("c_Ldata313", 0x100e40),
    ("c_Ldata314", 0x100e80),
    ("c_Ldata315", 0x100ec0),
    ("c_Ldata316", 0x100f00),
    ("c_Ldata317", 0x100f40),
    ("c_Ldata318", 0x100f80),
    ("c_Ldata319", 0x100fc0),
    ("c_Ldata31a", 0x101000),
    ("c_Ldata31b", 0x101040),
    ("c_Ldata31c", 0x101080),
    ("c_Ldata31d", 0x1010c0),
    ("c_Ldata31e", 0x101100),
    ("c_Ldata31f", 0x101140),
    ("c_Ldata320", 0x101180),
    ("c_Ldata321", 0x1011c0),
    ("c_Ldata322", 0x101200),
    ("c_Ldata323", 0x101240),
    ("c_Ldata324", 0x101280),
    ("c_Ldata325", 0x1012c0),
    ("c_Ldata326", 0x101300),
    ("c_Ldata327", 0x101340),
    ("c_Ldata328", 0x101380),
    ("c_Ldata329", 0x1013c0),
    ("c_Ldata32a", 0x101400),
    ("c_Ldata4df", 0x101440),
    ("c_Ldata4e0", 0x101480),
    ("c_Ldata4e1", 0x1014c0),
    ("c_Ldata4e2", 0x101500),
    ("c_Ldata62e", 0x101540),
    ("c_Ldata62f", 0x101580),
    ("c_Ldata630", 0x1015c0),
    ("c_Ldata631", 0x101600),
    ("memcpy", 0x101640),
    ("memset", 0x101680)]

def spec : LinkSpec :=
  ({ funcs := [srcT1, srcFn, srcHm1024, srcHm64].map fun s => { clif := s, ra := "{}" }, names := [], sizes := [],
     outside := outsideSyms, symNames := ["_RNxC6blake312H8VyKrN06y6O", "_RNxC6blake312HaAaAld6ttcY", "_RNxC6blake312HeeNT2KrHqJT", "_RNxC6blake312HiBLLRjIXZVt"], R := 0x1000000 } : LinkSpec).placedProductionWith lower true

def file0 : ByteArray :=
  placeholder spec.R spec.size (spec.addrs.map fun p => (BinCheck.symName p.1, p.2))

def input : SemanticStackBound.CompilerInput := SemanticCompilerWith.input lower spec true
def res : Res := spec.input0.resultsProductionWith lower true

def checks : Bool :=
  !SemanticStackBound.okBTSR input && SemanticStackBound.okBTSRI input &&
    failsWith (TypedStockShared.stockFailsR spec res) "_RNxC6blake312H8VyKrN06y6O" "outFits" &&
    failsWith (TypedStockShared.stockFailsR spec res) "_RNxC6blake312HaAaAld6ttcY" "indScope/indSig" &&
    failsWith (TypedStockShared.stockFailsR spec res) "_RNxC6blake312HaAaAld6ttcY"
      "subset: indirect-call signatures" &&
    (TypedStockShared.stockFailsRI spec res).isEmpty &&
    (SemanticCompilerWith.attemptT lower spec file0).toBool

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checks_true : checks = true := by native_decide -- witness: native_decide

theorem parts : SemanticStackBound.okBTSR input = false ∧ SemanticStackBound.okBTSRI input = true ∧
    (∃ e ∈ TypedStockShared.stockFailsR spec res, e.1 = "_RNxC6blake312H8VyKrN06y6O" ∧ "outFits" ∈ e.2) ∧
    (∃ e ∈ TypedStockShared.stockFailsR spec res, e.1 = "_RNxC6blake312HaAaAld6ttcY" ∧ "indScope/indSig" ∈ e.2) ∧
    ∃ file, SemanticCompilerWith.attemptT lower spec file0 = .ok file := by
  have h := checks_true
  simp only [checks, failsWith, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, ho⟩, hi⟩, -⟩, -⟩, ha⟩ := h
  refine ⟨hb, hr, ho, hi, ?_⟩
  cases r : SemanticCompilerWith.attemptT lower spec file0 with
  | error m => rw [r] at ha; cases ha
  | ok file => exact ⟨file, rfl⟩

/-- **`attemptT_correct` applies to blake3's `test_hash_many_fn`**: every run of it, through its indirect calls
with stack-passed arguments into `hash_many`, is refined by the executable's. -/
theorem correct_applies_fn : AppliesAt lower spec file0 "_RNxC6blake312HaAaAld6ttcY" :=
  have ⟨_, hf⟩ := parts.2.2.2.2
  applies_at hf (by native_decide) -- witness: native_decide

/-- **`attemptT_correct` applies to blake3's `test_hash_many#1`**, which takes the addresses of the two
`hash_many`s without calling them. -/
theorem correct_applies_t1 : AppliesAt lower spec file0 "_RNxC6blake312H8VyKrN06y6O" :=
  have ⟨_, hf⟩ := parts.2.2.2.2
  applies_at hf (by native_decide) -- witness: native_decide

end E2E.OutFitsR1RealWitness
