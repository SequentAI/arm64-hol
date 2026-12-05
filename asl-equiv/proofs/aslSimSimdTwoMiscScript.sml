Theory aslSimSimdTwoMisc
Ancestors aslSimSimdTwoMiscEstimate aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslMemLib wordsLib intLib blastLib

open aslSimCryptoLib aslSimSimdLib

val execute_rules =
  [armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_add_pairwise_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_unary_clsz_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_unary_cnt_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_extract_nosat_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_not_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_rbit_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_rev_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_unary_shift_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_special_recip_int_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int_def]

val DECODE_TAC = DECODE_WITH_TAC (crypto_compset (map crypto_equation_head execute_rules) [])

val EXPAND_EXECUTE_TAC =
  simp_tac numeric_ss (execute_rules @ indices @
    [armv9_p1Theory.id_def, LET_THM, combinTheory.UPDATE_EQ,
     sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def])

val arithmetic_rules = List.concat (map (fn width =>
  map (fn th => at_width th width)
    [integer_subrange_word, simd_sat_q, simd_signed_sat_q, simd_unsigned_sat_q, count_leading_zero_bits_word,
     count_leading_sign_bits_word, bit_count_word]) lane_widths)

fun LOOP_WITH_TAC extra =
  asm_simp_tac value_ss
    (extra @ elem_rules @ foreach_rules @ part_rules @ arithmetic_rules @
     [simd_shl_int_general, asl_int_word, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.Ones_def, armv9_p1Theory.sail_ones_def, armv9_p1Theory.Zeros_def,
      sail2_operators_mwordsTheory.not_vec_def, sail2_operators_mwordsTheory.zeros_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def,
      sail2_valuesTheory.nat_of_int_def, combinTheory.I_THM, integerTheory.INT_ABS_NUM,
      integerTheory.NUM_OF_INT, integerTheory.int_gt, integerTheory.int_ge, armv9_typesTheory.CompareOp_case_def, armv9_p1Theory.id_def,
      lemTheory.w2ui_def, armv9_typesTheory.CountOp_distinct,
      unsigned_recip_estimate_word, unsigned_rsqrt_estimate_word,
      sail2_concurrency_interfaceTheory.bind_def, combinTheory.UPDATE_EQ,
      undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
      undefined_overrideTheory.undefined_bitvector0_def, bind_return_fail,
      pairTheory.pair_case_def, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM,
      wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
      wordsTheory.WORD_EXTRACT_ZERO2, arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0])

val LOOP_TAC = LOOP_WITH_TAC []
val PAIR_LOOP_TAC = LOOP_WITH_TAC [extract_disjoint_insert]

val lane_loops = List.concat (map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    map (fn tm =>
      REWRITE_CONV [two_misc_lanes_def, pair_add_lanes_def, narrow_lanes_def,
                    shll_lanes_def, simd_reverse_def] tm
      |> SIMP_RULE numeric_ss [LET_THM])
      [``two_misc_lanes u size code esize ^count n d``,
       ``pair_add_lanes u acc esize ^count n d``,
       ``narrow_lanes u code esize ^count n``,
       ``shll_lanes esize ^count n``,
       ``simd_reverse ^count group esize n``]
  end) [1,2,4,8,16])

val lane_masks = map (fn w => EVAL ``simd_lane_mask ^(numSyntax.term_of_int w)``) lane_widths

val VALUE_TAC =
  simp_tac value_ss [two_misc_value_def, LET_THM, get_vec] >>
  simp_tac value_ss (two_misc_elem_def :: saturate_def :: test_mask_def :: LET_THM :: lane_loops) >>
  simp_tac value_ss (low_extracts @ lane_extracts @ lane_inserts @ lane_ints @ high_extracts @
    aslMemLib.insert_chains @ map (at_width simd_insert_whole_word) lane_widths @
    [simd_concat_low_half, wordsTheory.LSL_BITWISE, wordsTheory.LSL_ADD,
     integer_wordTheory.w2w_i2w, wordsTheory.w2n_w2w, wordsTheory.WORD_OR_CLAUSES,
     wordsTheory.SHIFT_ZERO, wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
     AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]) >>
  simp_tac value_ss
    [add_vec_word, wordsTheory.WORD_ADD_0, GSYM integer_wordTheory.word_i2w_add,
     integer_wordTheory.i2w_w2i, integer_wordTheory.i2w_pos, wordsTheory.n2w_w2n,
     integerTheory.INT_ADD_LID, integerTheory.INT_ABS, AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]

Theorem misc_abs_neg[local]:
  asl_sim_both (SimdTwoMisc scalar q u size 11w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem test_mask_cast[local]:
  dimindex(:α) ≤ 64 ⇒
  (w2w (if c then ¬(0w:word64) else 0w):α word) =
    if c then ¬0w else 0w
Proof
  strip_tac >> Cases_on `c` >> simp[wordsTheory.w2w_0] >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
    [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def, wordsTheory.w2w,
     wordsTheory.word_1comp_def, wordsTheory.word_0] >>
  rpt strip_tac >> `x < 64` by decide_tac >> simp[wordsTheory.WORD_NEG_1_T]
QED

Theorem misc_compare[local]:
  opc = 8w ∨ opc = 9w ∨ opc = 10w ⇒
    asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss (map (at_width test_mask_cast) lane_widths)))
QED

Theorem misc_saturating[local]:
  opc = 3w ∨ opc = 7w ⇒
    asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem shll_lane[local]:
  dimindex(:β) = 2 * dimindex(:α) ⇒
  (i2w (shl_int (w2i (w:α word)) (&dimindex(:α))):β word) =
    w2w w << dimindex(:α)
Proof
  strip_tac >>
  `dimindex(:α) ≤ dimindex(:β)` by decide_tac >>
  `(i2w (w2i w):β word) = sw2sw w` by
    (mp_tac (Q.SPEC `w2i (w:α word)` (INST_TYPE [alpha |-> beta, beta |-> alpha]
      integer_wordTheory.sw2sw_i2w)) >>
     asm_simp_tac bool_ss
       [integer_wordTheory.i2w_w2i, integer_wordTheory.w2i_le, integer_wordTheory.w2i_ge]) >>
  simp_tac bool_ss [simd_shl_int, GSYM integer_wordTheory.word_i2w_mul,
                    integer_wordTheory.i2w_pos] >>
  CONV_TAC (LHS_CONV (REWR_CONV wordsTheory.WORD_MULT_COMM)) >>
  PURE_REWRITE_TAC [GSYM wordsTheory.WORD_MUL_LSL] >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def, wordsTheory.word_lsl_def] >>
  rpt strip_tac >>
  `x - dimindex(:α) < dimindex(:α) ∧ x - dimindex(:α) < dimindex(:β)` by decide_tac >>
  asm_simp_tac bool_ss [wordsTheory.sw2sw, wordsTheory.w2w] >>
  decide_tac
QED

val shll_lanes = map (fn w => at_widths shll_lane (w, 2 * w)) [8,16,32]

Theorem misc_long[local]:
  asl_sim_both (SimdTwoMisc scalar q u size 19w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss (shll_lanes @ [wordsTheory.w2w_LSL, wordsTheory.w2w_w2w,
                                    wordsTheory.WORD_ALL_BITS]) >>
    blastLib.BBLAST_TAC))
QED

Theorem pair_add_cast[local]:
  dimindex(:α) ≤ 64 ⇒
  (w2w ((w2w (a:α word):word64) + i2w x):α word) = a + i2w x
Proof
  strip_tac >>
  simp[wordsTheory.WORD_w2w_OVER_ADD, w2w_w2w_wide,
       integer_wordTheory.w2w_i2w, wordsTheory.WORD_ALL_BITS]
QED

Theorem misc_pair_add[local]:
  opc = 2w ∨ opc = 6w ⇒
    asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    PAIR_LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss [extract_disjoint_insert, GSYM integer_wordTheory.i2w_pos,
                        integer_wordTheory.word_i2w_add] >>
    simp_tac value_ss (map (at_width pair_add_cast) lane_widths @
      [integer_wordTheory.w2w_i2w, AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC])))
QED

Theorem misc_narrow[local]:
  opc = 18w ∨ opc = 20w ⇒
    asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss lane_masks >>
    blastLib.BBLAST_TAC))
QED

val xor_shift_cast = map (fn w =>
  let val x = mk_var ("x", wordsSyntax.mk_word_type (word_type w))
  in blastLib.BBLAST_PROVE
    ``w2w (^x ?? (^x >>> 1)):word64 = w2w ^x ?? ((w2w ^x : word64) >>> 1)``
  end) [8,16,32,64]

Theorem misc_leading_count[local]:
  asl_sim_both (SimdTwoMisc scalar q u size 4w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss (xor_shift_cast @ [wordsTheory.w2w_n2w, integer_wordTheory.i2w_pos])))
QED

val byte_head =
  ISPECL [``0n``, ``bitstring$w2v (w:word8)``] listTheory.EL_MAP
  |> SIMP_RULE value_ss [bitstringTheory.length_w2v, bitstringTheory.el_w2v]
  |> REWRITE_RULE [listTheory.EL]

Theorem reverse_bit_bool[local]:
  bool_of_bitU (Bit (vec_of_bits [if c then B1 else B0] : word1)) = SOME c
Proof
  Cases_on `c` >> EVAL_TAC
QED

Theorem reverse_byte[local]:
  foreach [0; 1; 2; 3; 4; 5; 6; 7] (out:word8)
    (λi rev. update_vec_dec rev (7 - i)
      (Bit (vec_of_bits [access_vec_dec (w:word8) i]))) = word_reverse w
Proof
  simp[sail2_valuesTheory.foreach_def, sail2_operators_mwordsTheory.access_vec_dec_def,
    sail2_valuesTheory.access_bv_dec_def, sail2_valuesTheory.access_list_def,
    sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
    sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
    sail2_valuesTheory.nat_of_int_def, bitstringTheory.length_w2v,
    listTheory.EL_MAP, bitstringTheory.el_w2v, byte_head] >>
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
    sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
    sail2_valuesTheory.update_mword_dec_def, sail2_valuesTheory.update_mword_bool_dec_def,
    sail2_valuesTheory.maybe_failwith_def, sail2_valuesTheory.nat_of_int_def,
    sail2_valuesTheory.bitU_of_bool_def, reverse_bit_bool] >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  simp[fcpTheory.FCP_UPDATE_def, fcpTheory.FCP_BETA, wordsTheory.word_reverse_def] >>
  `x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7` by decide_tac >>
  gvs[]
QED

val reverse_byte_n2w =
  Q.SPEC `w2n (w:word8)` (INST_TYPE [alpha |-> ``:8``] wordsTheory.word_reverse_n2w)
  |> SIMP_RULE value_ss [wordsTheory.n2w_w2n] |> SYM

val not_byte =
  blastLib.BBLAST_PROVE ``(w2w (¬(w2w (w:word8):word64)):word8) = ¬w``

Theorem misc_bytewise[local]:
  asl_sim_both (SimdTwoMisc scalar q u size 5w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_WITH_TAC [reverse_byte] >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss [wordsTheory.w2w_n2w, reverse_byte_n2w, not_byte, w2w_w2w_wide, wordsTheory.w2w_id,
                        AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]))
QED

Theorem commute_insert[local]:
  h < l' ⇒
  bit_field_insert h l (a:α word) (bit_field_insert h' l' (b:α word) (w:β word)) =
  bit_field_insert h' l' b (bit_field_insert h l a w)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.bit_field_insert_def, wordsTheory.word_modify_def] >>
  Cases_on `l ≤ x ∧ x ≤ h` >> Cases_on `l' ≤ x ∧ x ≤ h'` >> fs[] >>
  decide_tac
QED

val masked_extracts = List.concat (map (fn w =>
  List.tabulate (128 div w, fn i =>
    let
      val lo = numSyntax.term_of_int (i * w)
      val hi = numSyntax.term_of_int ((i + 1) * w - 1)
      val ty = word_type w
      val field = wordsSyntax.mk_word_extract (hi, lo, ``v:word128``, ty)
      val mask = wordsSyntax.mk_n2w (numSyntax.mk_numeral
        (Arbnum.- (Arbnum.pow (Arbnum.two, Arbnum.fromInt w), Arbnum.one)), ``:128``)
    in blastLib.BBLAST_PROVE
      ``((v:word128) >>> ^lo) && ^mask = (w2w ^field : word128)``
    end)) lane_widths)

Theorem misc_reverse[local]:
  opc = 0w ∨ opc = 1w ⇒
    asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss (commute_insert :: aslMemLib.insert_chains @ lane_masks @ masked_extracts @
      [wordsTheory.SHIFT_ZERO, AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]) >>
    blastLib.BBLAST_TAC))
QED

Theorem estimate_cast[local]:
  (w2w (if c then 0xffffffffw else (n2w x:word64) << 23):word32) =
    (if c then 0xffffffffw else n2w x << 23) ∧
  (w2w (if c then (n2w x:word64) << 23 else 0xffffffffw):word32) =
    (if c then n2w x << 23 else 0xffffffffw)
Proof
  Cases_on `c` >> simp[wordsTheory.w2w_LSL, wordsTheory.w2w_n2w, wordsTheory.WORD_ALL_BITS,
                         wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w]
QED

Theorem estimate_bit[local]:
  word_bit 31 (w2w (w:word32):word64) ⇔ word_bit 31 w
Proof
  simp[wordsTheory.word_bit_def, wordsTheory.w2w]
QED

Theorem misc_estimate[local]:
  asl_sim_both (SimdTwoMisc scalar q u size 28w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[two_misc_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC >>
    simp_tac value_ss [estimate_cast, estimate_bit,
                        AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]))
QED

Theorem asl_sim_simd_two_misc:
  asl_sim_both (SimdTwoMisc scalar q u size opc d n)
Proof
  Cases_on `two_misc_ok scalar q u size opc` >-
    (wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (gvs[two_misc_ok_def, LET_THM] >>
       simp[misc_reverse, misc_pair_add, misc_saturating, misc_leading_count,
            misc_bytewise, misc_compare, misc_abs_neg, misc_narrow, misc_long, misc_estimate]))) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
