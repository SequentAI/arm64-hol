structure aslSimSimdThreeSameLib =
struct

open HolKernel boolLib bossLib
open arm64SimdTheory aslLemmasTheory aslMemLemmasTheory aslSimSimdArithTheory aslSimSimdLanesTheory
open aslSimCryptoLib aslSimSimdLib

fun execution_tactics execute_rules =
  (DECODE_WITH_TAC (crypto_compset (map crypto_equation_head execute_rules) []),
   simp_tac numeric_ss (execute_rules @ indices @
     [armv9_p1Theory.id_def, LET_THM, combinTheory.UPDATE_EQ,
      sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def]))

val arithmetic_rules = List.concat (map (fn width =>
  map (fn th => at_width th width)
    [integer_subrange_word, simd_sat_q, simd_signed_sat_q, simd_unsigned_sat_q]) lane_widths)

val right_shifts = map (fn n =>
  INST [``n:num`` |-> numSyntax.term_of_int n] simd_rshr
  |> SIMP_RULE numeric_ss []) [16,32]

fun LOOP_TAC extra =
  asm_simp_tac value_ss
    (extra @ elem_rules @ foreach_rules @ arithmetic_rules @ right_shifts @
     [asl_int_word, simd_shr_int, diff_abs, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.Ones_def, armv9_p1Theory.sail_ones_def, armv9_p1Theory.Zeros_def,
      sail2_operators_mwordsTheory.not_vec_def, sail2_operators_mwordsTheory.zeros_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def, add_vec_word,
      sail2_operators_mwordsTheory.sub_vec_def, extract_disjoint_insert,
      sail2_valuesTheory.nat_of_int_def, combinTheory.I_THM, integerTheory.INT_ABS_NUM,
      integerTheory.NUM_OF_INT, integerTheory.int_gt, integerTheory.int_ge,
      armv9_typesTheory.CompareOp_case_def, armv9_p1Theory.id_def, lemTheory.w2ui_def,
      sail2_concurrency_interfaceTheory.bind_def, combinTheory.UPDATE_EQ,
      undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
      undefined_overrideTheory.undefined_bitvector0_def, bind_return_fail,
      pairTheory.pair_case_def, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM,
      wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
      wordsTheory.WORD_EXTRACT_ZERO2, arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0])

val lane_loops = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [three_same_lanes_def] ``three_same_lanes u size code esize elements ^count n m d``
    |> SIMP_RULE numeric_ss [LET_THM]
  end) [1,2,4,8,16]

val word_or_ac = AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC

fun EXPAND_VALUE_TAC extra =
  simp_tac value_ss [three_same_value_def, LET_THM, get_vec] >>
  simp_tac value_ss
    (extra @ (three_same_elem_def :: saturate_def :: test_mask_def ::
     int_shr_def :: LET_THM :: lane_loops))

val LANE_VALUE_TAC =
  simp_tac value_ss (low_extracts @ lane_extracts @ lane_inserts @ lane_ints @
    aslMemLib.insert_chains @ map (at_width simd_insert_whole_word) lane_widths @
    [wordsTheory.LSL_BITWISE, wordsTheory.LSL_ADD, integer_wordTheory.w2w_i2w,
     wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO, wordsTheory.w2w_id,
     wordsTheory.WORD_ALL_BITS, word_or_ac])

val cast_int_select =
  INST [``f:int -> α word`` |-> ``i2w:int -> α word``]
    (INST_TYPE [alpha |-> ``:int``, beta |-> alpha] (SPEC_ALL COND_RAND))

val min_max_rules =
  integerTheory.INT_MIN :: GSYM (CONJUNCT2 reduce_limit) :: cast_int_select ::
  map (at_width narrow_select) lane_widths

val narrow_arithmetic_rules =
  List.concat (map (fn w =>
    CONJUNCTS (SPEC_ALL (at_width narrow_word_arithmetic w))) lane_widths)

fun FINISH_VALUE_TAC extra =
  simp_tac value_ss
    (extra @ [integer_wordTheory.w2w_i2w, add_vec_word, wordsTheory.WORD_ADD_0,
     integer_wordTheory.i2w_w2i, integer_wordTheory.i2w_pos, wordsTheory.n2w_w2n,
     integerTheory.INT_ADD_LID, word_or_ac])

val CASES_TAC =
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `size`

end
