Theory aslSimSimdThreeDifferent
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdPoly aslSimSimdVec arm64Asl arm64Crypto arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslMemLib wordsLib

open aslSimCryptoLib aslSimSimdLib

val elem_rules = List.concat (map (fn total =>
  map (fn w => at_widths simd_elem_read (w, total)) (List.filter (fn w => w <= total) lane_widths) @
  map (fn w => at_widths simd_elem_set (w, total)) (List.filter (fn w => w <= total) (128 :: lane_widths)))
  [16, 32, 64, 128])

val execute_rules =
  [armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_diff_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly_def]

val decode_cmp = crypto_compset
  (crypto_equation_head armv9_p3Theory.HaveBit128PMULLExt_def ::
   map crypto_equation_head execute_rules) []
val DECODE_TAC = CONV_TAC (DEPTH_CONV (fn t =>
  if can (match_term ``DecodeA64 pc opcode st``) t
  then computeLib.WEAK_CBV_CONV decode_cmp t else raise UNCHANGED))

val word_reads = map (at_width simd_v_read_width) [16,32,64,128]

val part_rules = List.concat (map (fn th =>
  map (fn b => INST [``high:bool`` |-> b] th |> SIMP_RULE numeric_ss []) [``T``,``F``])
  [simd_vpart_read64, simd_vpart_write64]) @ map (at_width simd_vpart_read_scalar) [16,32]

val round_rules = map (fn w =>
  INST [``n:num`` |-> numSyntax.term_of_int w] simd_rshr
  |> SIMP_RULE numeric_ss []) [8,16,32]

Theorem extract_disjoint_insert[local]:
  h < lo ∨ hi < l ⇒
  ((h >< l) (bit_field_insert hi lo (v:α word) (r:β word)):γ word) = (h >< l) r
Proof
  PURE_REWRITE_TAC [wordsTheory.bit_field_insert_def] >>
  ACCEPT_TAC
    (INST [``base:num`` |-> ``lo:num``, ``top:num`` |-> ``hi:num``,
           ``x:β word`` |-> ``r:β word``,
           ``f:num -> bool`` |-> ``λi. (v:α word) ' (i - lo)``]
      (INST_TYPE [alpha |-> ``:β``, beta |-> ``:γ``] (SPEC_ALL crypto_extract_disjoint))
     |> CONV_RULE (DEPTH_CONV BETA_CONV))
QED

Theorem diff_abs[local]:
  ABS (x - y) = if x < y then y - x else x - y
Proof
  simp[integerTheory.INT_ABS, integerTheory.INT_LT_SUB_RADD,
       integerTheory.INT_NEG_SUB, integerTheory.INT_ADD_LID]
QED

val i2w_sub =
  Q.SPECL [`x - y:int`, `y:int`] integer_wordTheory.word_i2w_add
  |> REWRITE_RULE [GSYM wordsTheory.WORD_EQ_SUB_LADD, integerTheory.INT_SUB_ADD]

val arithmetic_rules = [asl_int_word, extract_disjoint_insert, diff_abs] @ round_rules @
  List.concat (map (fn w => map (fn th => at_width th w)
    [integer_subrange_word, simd_signed_sat_q, simd_w2i_saturate]) lane_widths)

val indices = map (fn k => EVAL ``index_list 0 ^(intSyntax.term_of_int (Arbint.fromInt (k - 1))) 1``) [1,2,4,8]

val foreach_rules = map (fn xs =>
  INST [``l:int list`` |-> xs]
    (INST_TYPE [alpha |-> ``:int``] (SPEC_ALL aslLemmasTheory.foreachM_rw))
  |> SIMP_RULE bool_ss [listTheory.list_case_def]) [``[]:int list``, ``(i:int)::xs``]

val EXPAND_EXECUTE_TAC =
  simp_tac numeric_ss (execute_rules @ indices @
    [armv9_p1Theory.id_def, LET_THM, combinTheory.UPDATE_EQ])

val LOOP_TAC =
  simp_tac value_ss
    (part_rules @ arithmetic_rules @ elem_rules @ foreach_rules @
     [armv9_p1Theory.id_def, lemTheory.w2ui_def,
      sail2_concurrency_interfaceTheory.bind_def, combinTheory.UPDATE_EQ,
      armv9_p1Theory.Zeros_def, sail2_operators_mwordsTheory.zeros_def,
      undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
      undefined_overrideTheory.undefined_bitvector0_def, bind_return_fail,
      pairTheory.pair_case_def, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM,
      wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
      wordsTheory.WORD_EXTRACT_ZERO2,
      arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0])

Theorem simd_pmull_enabled[local]:
  arm64_asl_ok asl ∨ arm64_asl_full asl ⇒
  HaveBit128PMULLExt ()
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value T, asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >>
  fs[armv9_p3Theory.HaveBit128PMULLExt_def, armv9_p1Theory.IsFeatureImplemented_def,
     sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.read_regS_def,
     sail2_state_monadTheory.readS_def, sail2_state_monadTheory.bindS_def,
     sail2_state_monadTheory.returnS_def, armv9_typesTheory.FeatureImpl_ref_def,
     arm64_asl_ok_def, arm64_asl_full_def] >>
  REWRITE_TAC [asl_features_eq, asl_features_v94_eq] >>
  EVAL_TAC
QED

fun READ_TAC (g as (asms, _)) =
  let
    val (rel, prof) = relate_state asms
    val check = INST [``scalar:bool`` |-> F] (MATCH_MP simd_fp_check prof)
      |> SIMP_RULE bool_ss []
    val reads = map (fn th => MATCH_MP th rel) word_reads
  in
    simp_tac numeric_ss (check :: MATCH_MP simd_pmull_enabled prof :: reads @ bind_simps @
      [combinTheory.UPDATE_EQ, wordsTheory.w2w_id,
       simd_update_qc_eval, simd_update_qc_setup, pairTheory.FST, pairTheory.SND]) g
  end

val lane_loops = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [three_diff_lanes_def] ``three_diff_lanes ^count u code esize n m d``
    |> SIMP_RULE numeric_ss [LET_THM]
  end) [1,2,4,8]

val pmull_lanes =
  REWRITE_CONV [pmull_bytes_def] ``pmull_bytes ^(funpow 8 numSyntax.mk_suc numSyntax.zero_tm) n m``
  |> SIMP_RULE numeric_ss []

val pmull_low = INST_TYPE [alpha |-> ``:128``, beta |-> ``:64``] wordsTheory.WORD_w2w_EXTRACT
  |> SIMP_RULE numeric_ss [wordsTheory.WORD_EXTRACT_MIN_HIGH]

val VALUE_TAC =
  simp_tac value_ss [three_diff_value_def, LET_THM, get_vec, pmull_value_def, pmull_lanes] >>
  simp_tac value_ss
    (three_diff_elem_def :: saturate_def :: simd_signed_saturate_idem :: LET_THM :: lane_loops) >>
  simp_tac value_ss (map (fn w =>
    INST_TYPE [beta |-> word_type w, gamma |-> ``:128``] simd_extract_low
    |> SIMP_RULE numeric_ss []) [16,32,64,128] @ lane_extracts @ lane_inserts @ lane_ints @
    high_extracts @ aslMemLib.insert_chains @ map (at_width simd_insert_whole_word) [32,64,128] @
    [simd_concat_low_half, wordsTheory.LSL_BITWISE, wordsTheory.LSL_ADD,
      integer_wordTheory.w2w_i2w, wordsTheory.w2n_w2w, wordsTheory.WORD_OR_CLAUSES,
      wordsTheory.SHIFT_ZERO, wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
      AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]) >>
  simp_tac value_ss
    [sail2_operators_mwordsTheory.add_vec_def, sail2_operators_mwordsTheory.sub_vec_def,
     sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def,
     GSYM integer_wordTheory.word_i2w_add, i2w_sub,
     integer_wordTheory.i2w_w2i, integer_wordTheory.i2w_pos, wordsTheory.n2w_w2n,
     integerTheory.INT_ADD_LID, wordsTheory.WORD_ADD_0]

Theorem three_diff_add_sub[local]:
  opc = 0w ∨ opc = 2w ∨ opc = 4w ∨ opc = 6w ⇒ asl_sim_both (SimdThreeDifferent F q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem three_diff_mul[local]:
  opc = 16w ∨ opc = 20w ∨ opc = 24w ⇒ asl_sim_both (SimdThreeDifferent F q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem three_diff_diff[local]:
  opc = 10w ∨ opc = 14w ⇒ asl_sim_both (SimdThreeDifferent F q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem three_diff_narrow[local]:
  opc = 8w ∨ opc = 12w ⇒ asl_sim_both (SimdThreeDifferent F q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem three_diff_sat[local]:
  opc = 18w ∨ opc = 22w ∨ opc = 26w ⇒
  asl_sim_both (SimdThreeDifferent scalar q F size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem pmull_byte_cast[local]:
  (w2w (w2w (v:word128):word64):word16) = w2w v
Proof
  blastLib.BBLAST_TAC
QED

Theorem three_diff_pmull[local]:
  asl_sim_both (SimdThreeDifferent F q F size 28w d n m)
Proof
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_different_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss [simd_polynomial_mult, pmull_byte_cast] >>
    simp_tac value_ss (pmull_low :: high_extracts)))
QED



Theorem asl_sim_simd_three_different:
  asl_sim_both (SimdThreeDifferent scalar q u size opc d n m)
Proof
  Cases_on `three_different_ok scalar q u size opc` >-
    (wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
       (gvs[three_different_ok_def, LET_THM] >>
        simp[three_diff_add_sub, three_diff_diff, three_diff_mul,
             three_diff_narrow, three_diff_sat, three_diff_pmull]))) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
