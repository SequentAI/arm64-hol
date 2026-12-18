Theory aslCompleteFpsimdScalar
Ancestors aslCompleteCommon aslCompleteFpsimdScalarPending aslSimScalar aslSimScalarFp
  aslSimFpSqrt aslSimFpFromGpr aslSimFpToGpr aslSimFpBinary arm64Asl
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib

Definition modeled_scalar_def:
  modeled_scalar (w:word32) ⇔
    w && 0xfffffc00w ∈
     {0x1e260000w; 0x9e660000w; 0x9e670000w; 0x1e270000w; 0x9eae0000w; 0x9eaf0000w;
      0x1e604000w; 0x1e60c000w; 0x1e614000w; 0x1e61c000w} ∨
   w && 0xffe0fc00w ∈ {0x1e602800w; 0x1e603800w; 0x1e600800w; 0x1e601800w} ∨
   w && 0xffe0fc07w = 0x1e602000w ∨
   w && 0x7ffefc00w = 0x1e620000w ∨
   w && 0x7ffffc00w = 0x1e600000w
End

val scalar = ``(w:word32) && 0x50000000w = 0x10000000w``
val reduce_scalar = reduce_fpsimd_domain scalar
val pending = reject_pending [asl_fpsimd_scalar_pending_def]

fun split_fields bits = EVERY (map split_fpsimd_bit bits)

fun reject_modeled (asms, g) =
  let
    val word = ``modeled_scalar w``
    val unfold = REWR_CONV modeled_scalar_def THENC
      SIMP_CONV bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]
    val expanded = unfold word
    val admitted = EQ_MP (SYM expanded) (word_implies (word_facts asms) (rhs (concl expanded)))
  in CONTR_TAC (MP (NOT_ELIM (ASSUME (mk_neg word))) admitted) (asms,g) end

fun on_size sf ft tactic (asms,g) =
  let
    val (known,value) = fixed_bits (word_facts asms)
    val mask = if isSome sf then 0wx80c00000 else 0wx00c00000
    val ty = Word.<< (Word.fromInt ft, 0w22)
    val bits = if sf = SOME true then Word.orb (ty,0wx80000000) else ty
  in
    if Word.andb (known,mask) = mask andalso Word.andb (value,mask) = bits
    then tactic (asms,g) else ALL_TAC (asms,g)
  end

val on_type = on_size NONE
val on_word = on_size (SOME false)
val on_doubleword = on_size (SOME true)
val pending_or_reject = pending ORELSE reject_with_exec
val transfer_or_reject = pending ORELSE reject_modeled ORELSE reject_with_exec
val open_fixed = with_msb ALL_CONV 15 10
val reject_open_fixed = simp_tac bool_ss
  ([LET_THM, sail2_concurrency_interfaceTheory.bind_def, aslLemmasTheory.bind_throw,
    armv9_p1Theory.undefined_FPConvOp_def, armv9_p1Theory.undefined_FPRounding_def,
    undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.internal_pick1_def,
    sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def] @
    aslCompleteLoadStoreFeaturesLib.exception_simps)
val conversion = on_see 275 275
val register_transfer = on_see 295 295
val signed_fixed = on_see 336 336
val unsigned_fixed = on_see 337 337
val fp_to_signed = on_see 334 334
val fp_to_unsigned = on_see 335 335
val fixed_point = on_see 334 337

Triviality unmodeled_scalar_rejects:
  w && 0x50000000w = 0x10000000w ∧
  ¬asl_fpsimd_scalar_pending w ∧
  ¬modeled_scalar w ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  rpt split_fpsimd >>
  close_undefined >>
  conversion (split_fields [22,23,15,16]) >>
  conversion (on_type 0 pending_or_reject) >>
  conversion (on_type 1 pending_or_reject) >>
  conversion (on_type 2 pending_or_reject) >>
  conversion (on_type 3 pending_or_reject) >>
  register_transfer (split_fields [31,23,22,19,16]) >>
  register_transfer (on_word 0 transfer_or_reject) >>
  register_transfer (on_word 1 transfer_or_reject) >>
  register_transfer (on_word 2 transfer_or_reject) >>
  register_transfer (on_word 3 transfer_or_reject) >>
  register_transfer (on_doubleword 0 transfer_or_reject) >>
  register_transfer (on_doubleword 1 transfer_or_reject) >>
  register_transfer (on_doubleword 2 transfer_or_reject) >>
  register_transfer (on_doubleword 3 transfer_or_reject) >>
  fixed_point (split_fields [22,23,31]) >>
  fixed_point (on_type 2 reject_with_exec) >>
  fixed_point (pending ORELSE split_fpsimd_bit 15) >>
  fp_to_signed (on_type 0 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 0 (pending ORELSE open_fixed)) >>
  fp_to_signed (on_type 1 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 1 (pending ORELSE open_fixed)) >>
  fp_to_signed (on_type 3 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 3 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 0 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 0 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 1 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 1 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 3 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 3 (pending ORELSE open_fixed)) >>
  fixed_point reject_open_fixed >>
  on_see 72 72 pending >>
  on_see 211 214 (split_fields [22,23]) >>
  on_see 243 249 (split_fields [22,23]) >>
  on_see 272 274 (split_fields [22,23]) >>
  on_see 284 297 (split_fields [22,23]) >>
  on_see 284 297 (on_type 2 (split_fpsimd_bit 31)) >>
  on_see 344 348 (split_fields [22,23]) >>
  on_see 349 352 (split_fields [22,23]) >>
  on_see 407 411 (split_fields [22,23]) >>
  on_see 456 462 (split_fields [22,23]) >>
  on_see 211 214 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 211 214 pending_or_reject >>
  on_see 243 244 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 243 244 pending_or_reject >>
  on_see 248 249 pending_or_reject >>
  on_see 272 274 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 272 274 pending_or_reject >>
  on_see 284 285 pending_or_reject >>
  on_see 286 287 pending_or_reject >>
  on_see 288 289 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 288 289 pending_or_reject >>
  on_see 290 291 pending_or_reject >>
  on_see 292 293 pending_or_reject >>
  on_see 294 294 pending >>
  on_see 296 297 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 296 297 pending_or_reject >>
  on_see 344 348 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 344 348 pending_or_reject >>
  on_see 349 352 pending_or_reject >>
  on_see 407 411 (on_type 1 (pending ORELSE reject_modeled ORELSE reject_with_exec)) >>
  on_see 407 411 pending_or_reject >>
  on_see 438 441 pending >>
  on_see 456 456 pending_or_reject >>
  on_see 457 457 pending_or_reject >>
  on_see 458 458 pending_or_reject >>
  on_see 459 459 pending_or_reject >>
  on_see 460 460 pending_or_reject >>
  on_see 461 461 pending_or_reject >>
  on_see 462 462 pending_or_reject >>
  asm_simp_tac bool_ss []
QED

fun reduce_classifier facts tm =
  if not (is_cond tm) then REFL tm
  else
    let val guard = #1 (boolSyntax.dest_cond tm)
        val th = word_truth facts guard
        val branch = (RATOR_CONV (RATOR_CONV (RAND_CONV (K th))) THENC
                      PURE_ONCE_REWRITE_CONV [COND_CLAUSES]) tm
    in TRANS branch (reduce_classifier facts (rhs (concl branch))) end

fun classify_root_tac (asms,g) =
  CONV_TAC (LAND_CONV (reduce_classifier (word_facts asms))) (asms,g)

Triviality scalar_classify:
  (w:word32) && 0x7f000000w = 0x1e000000w ⇒
  classify armv9_4 w =
    classify_simd armv9_4 w (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16))
Proof
  strip_tac >> PURE_ONCE_REWRITE_TAC [classification] >>
  classify_root_tac >> REWRITE_TAC [armv9_4_def]
QED

val scalar_classification = SIMP_CONV (srw_ss())
  [classify_simd_def, armv9_4_def, LET_THM, simd_transfer_base_def,
   aes_base_def, fp_unary_base_def, fp_binary_base_def]
  ``classify_simd armv9_4 (w:word32) (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16))``

val decoded_sim_if = mk_decoded_sim_if ()
val scalar_simps = map (CONJUNCT2 o REWRITE_RULE [asl_sim_both_def] o SPEC_ALL)
  [asl_sim_fmov_w_both, aslSimScalarTheory.asl_sim_fmov_x_both,
   aslSimScalarTheory.asl_sim_fmov_to_d_both, asl_sim_fmov_to_s_both,
   asl_sim_fmov_high_to_x_both, asl_sim_fmov_x_to_high_both] @
  [asl_sim_fp_unary_sign, asl_sim_fp_sqrt, asl_sim_fp_binary, asl_sim_fp_compare,
   asl_sim_fp_from_gpr, asl_sim_fp_to_gpr, TypeBase.distinct_of ``:arm_fp_unary``]

val supported_decode =
  simp_tac bool_ss
    ([decoded_sim_if, optionTheory.option_case_def, encode_def, simd_transfer_base_def, fp_unary_base_def,
      fp_binary_base_def, reg_fields_def, insert_field_def, optionTheory.SOME_11] @
     flag_bits_at [3,4,16,31] @ scalar_simps) >>
  encoding_tac >> simp[]

fun scalar_case (asms,g) =
  let val facts = word_facts asms
      val major = word_implies facts ``(w:word32) && 0x7f000000w = 0x1e000000w``
      val is_case = can (match_term
        ``option$option_CASE (if c then x else y : arm64_instr option) z k``)
  in (PURE_REWRITE_TAC [decode_def, MP scalar_classify major, scalar_classification] >>
      CONV_TAC (DEPTH_CONV (fn tm => if is_case tm then
        RATOR_CONV (RATOR_CONV (RAND_CONV (reduce_classifier facts))) tm
        else raise UNCHANGED)) >>
      supported_decode) (asms,g)
  end

Triviality modeled_scalar_simulates:
  modeled_scalar w ⇒ ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  simp_tac bool_ss [modeled_scalar_def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  strip_tac
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >- scalar_case
  >> scalar_case
QED

Theorem asl_fpsimd_scalar_rejects:
  w && 0x50000000w = 0x10000000w ∧
  ¬asl_fpsimd_scalar_pending w ∧
  ¬(∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  metis_tac[unmodeled_scalar_rejects, modeled_scalar_simulates]
QED
