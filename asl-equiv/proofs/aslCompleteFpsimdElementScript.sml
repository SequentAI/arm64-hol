Theory aslCompleteFpsimdElement
Ancestors aslCompleteCommon aslCompleteFpsimdRestPending aslSimSimdByElement arm64Isa
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib arm64IsaTheory

val reduce_element = reduce_fpsimd ``(w:word32) && 0x8f000400w = 0x0f000000w``
val classify_element = classify_with word_facts 8

Theorem decode_fpsimd_element:
  w && 0x8f000400w = 0x0f000000w ∧
  by_element_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12)) ⇒
  decode armv9_4 w =
    SOME (SimdByElement (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
       (w2w (w >>> 22)) (word_bit 21 w) (word_bit 20 w) (w2w (w >>> 16))
       (w2w (w >>> 12)) (word_bit 11 w) (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_element >> classify_element >> classify_element >> classify_element >>
  classify_element >> classify_element >> classify_element >> classify_element >>
  classify_element >> classify_element >> classify_element >> classify_element >>
  asm_simp_tac bool_ss
    ([encode_def, reg_fields_def, insert_field_def, optionTheory.option_case_def,
      optionTheory.SOME_11, COND_ID] @ flag_bits_at [11,20,21,28,29,30]) >>
  encoding_tac >> simp[]
QED

val seal_undefined = seal_feature_undefined ()

val pending = reject_pending [asl_fpsimd_element_fp_pending_def]

val fp_element_fields =
  pending ORELSE (split_fpsimd_bit 22 >> split_fpsimd_bit 21 >> split_fpsimd_bit 30)
val split_fp_index = pending ORELSE split_fpsimd_bit 11

fun reject_fp_index flag = on_known_bit 11 flag reject_with_exec

val complex_element = on_see 267 267
fun complex_size sz tactic (asms,g) =
  let val (mask,bits) = fixed_bits (word_facts asms)
      val field = Word.<< (Word.fromInt sz,0w22)
  in
    if Word.andb (mask,0wxc00000) = 0wxc00000 andalso
       Word.andb (bits,0wxc00000) = field
    then complex_element tactic (asms,g) else ALL_TAC (asms,g)
  end

val reject_integer_element =
  decode_layout_tac ``by_element_ok s q u sz opc``
    ``(w2w ((w:word32) >>> 12) : word4)`` reject_with_exec

val qrdmlah_feature_simps =
  [armv9_p4Theory.HaveQRDMLAHExt_def, armv9_p1Theory.IsFeatureImplemented_def,
   sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.read_regS_def,
   sail2_state_monadTheory.readS_def, sail2_state_monadTheory.bindS_def,
   sail2_state_monadTheory.returnS_def, armv9_typesTheory.FeatureImpl_ref_def]

fun split_feature_check (asms,g) =
  let
    val check = find_term (can (match_term
      ``if flag then throwS (Error_Undefined ()) else returnS ()``)) (result_set g)
    val (flag,_,_) = dest_cond check
  in ASM_CASES_TAC flag (asms,g) end

val prepare_fhm =
  simp_tac bool_ss [LET_THM, condition_bit 30] >>
  split_fpsimd_bit 30 >> asm_rewrite_tac []

val reject_element_fhm =
  feature_rejection ``FEAT_FHM`` armv9_p4Theory.HaveFP16MulNoRoundingToFP32Ext_def

Theorem asl_fpsimd_element_rejects:
  w && 0x8f000400w = 0x0f000000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬by_element_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12)) ∧
  ¬asl_fpsimd_element_fp_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  reduce_element >> reduce_element >> reduce_element >> reduce_element >>
  rpt split_fpsimd >>
  close_undefined >>
  on_see 74 79 pending >>
  complex_element (split_fpsimd_bit 22 >> split_fpsimd_bit 23) >>
  complex_size 0 (split_fpsimd_bit 30 >> reject_with_exec) >>
  complex_size 3 (split_fpsimd_bit 30 >> reject_with_exec) >>
  complex_size 1 (split_fpsimd_bit 30 >> (pending ORELSE split_fpsimd_bit 11)) >>
  complex_size 1 (TRY pending) >>
  complex_size 1 (on_known_bit 30 false reject_with_exec) >>
  complex_size 1 (on_known_bit 30 true reject_with_exec) >>
  complex_size 2 (split_fpsimd_bit 30 >> (pending ORELSE split_fpsimd_bit 21)) >>
  complex_size 2 (TRY pending) >>
  complex_size 2 (on_known_bit 30 false reject_with_exec) >>
  complex_size 2 (on_known_bit 30 true reject_with_exec) >>
  on_see 385 386 fp_element_fields >>
  on_see 385 385 split_fp_index >>
  on_see 385 385 (reject_fp_index false) >>
  on_see 385 385 (reject_fp_index true) >>
  on_see 386 386 split_fp_index >>
  on_see 386 386 (reject_fp_index false) >>
  on_see 386 386 (reject_fp_index true) >>
  on_see 387 388 fp_element_fields >>
  on_see 387 387 split_fp_index >>
  on_see 387 387 (reject_fp_index false) >>
  on_see 387 387 (reject_fp_index true) >>
  on_see 388 388 split_fp_index >>
  on_see 388 388 (reject_fp_index false) >>
  on_see 388 388 (reject_fp_index true) >>
  on_see 389 390 fp_element_fields >>
  on_see 389 389 split_fp_index >>
  on_see 389 389 (reject_fp_index false) >>
  on_see 389 389 (reject_fp_index true) >>
  on_see 390 390 split_fp_index >>
  on_see 390 390 (reject_fp_index false) >>
  on_see 390 390 (reject_fp_index true) >>
  on_see 391 392 fp_element_fields >>
  on_see 391 391 split_fp_index >>
  on_see 391 391 (reject_fp_index false) >>
  on_see 391 391 (reject_fp_index true) >>
  on_see 392 392 split_fp_index >>
  on_see 392 392 (reject_fp_index false) >>
  on_see 392 392 (reject_fp_index true) >>
  on_see 397 400 prepare_fhm >>
  on_see 397 397 reject_element_fhm >>
  on_see 398 398 reject_element_fhm >>
  on_see 399 399 reject_element_fhm >>
  on_see 400 400 reject_element_fhm >>
  on_see 412 413 fp_element_fields >>
  on_see 412 412 split_fp_index >>
  on_see 412 412 (reject_fp_index false) >>
  on_see 412 412 (reject_fp_index true) >>
  on_see 413 413 split_fp_index >>
  on_see 413 413 (reject_fp_index false) >>
  on_see 413 413 (reject_fp_index true) >>
  on_see 414 415 fp_element_fields >>
  on_see 414 414 split_fp_index >>
  on_see 414 414 (reject_fp_index false) >>
  on_see 414 414 (reject_fp_index true) >>
  on_see 415 415 split_fp_index >>
  on_see 415 415 (reject_fp_index false) >>
  on_see 415 415 (reject_fp_index true) >>
  on_see 416 417 fp_element_fields >>
  on_see 416 416 split_fp_index >>
  on_see 416 416 (reject_fp_index false) >>
  on_see 416 416 (reject_fp_index true) >>
  on_see 417 417 split_fp_index >>
  on_see 417 417 (reject_fp_index false) >>
  on_see 417 417 (reject_fp_index true) >>
  on_see 418 419 fp_element_fields >>
  on_see 418 418 split_fp_index >>
  on_see 418 418 (reject_fp_index false) >>
  on_see 418 418 (reject_fp_index true) >>
  on_see 419 419 split_fp_index >>
  on_see 419 419 (reject_fp_index false) >>
  on_see 419 419 (reject_fp_index true) >>
  on_see 694 697 reject_integer_element >>
  on_see 698 701 reject_integer_element >>
  on_see 702 706 reject_integer_element >>
  on_see 785 786 reject_integer_element >>
  on_see 853 854 reject_integer_element >>
  on_see 855 856 reject_integer_element >>
  on_see 865 866 reject_integer_element >>
  on_see 875 876 reject_integer_element >>
  on_see 877 878 reject_integer_element >>
  on_see 887 888 reject_integer_element >>
  on_see 889 890 reject_integer_element >>
  on_see 893 894 reject_integer_element >>
  on_see 899 900 reject_integer_element >>
  on_see 901 902 reject_integer_element >>
  on_see 993 994 reject_integer_element >>
  simplify_rejection >>
  simp_tac bool_ss (qrdmlah_feature_simps @ aslCompleteLoadStoreFeaturesLib.exception_simps) >>
  seal_undefined >>
  asm_simp_tac bool_ss aslCompleteLoadStoreFeaturesLib.exception_simps >>
  split_feature_check >>
  asm_simp_tac bool_ss
    (sail2_state_monadTheory.returnS_def :: aslCompleteLoadStoreFeaturesLib.exception_simps)
QED
