Theory aslSimSimdByElementDot
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec aslSimSimdDot arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib wordsLib

open aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib

val execute_rules =
  [armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_element_dotp_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp_def]

val DECODE_TAC = decode_tactic
  [armv9_p4Theory.HaveDOTPExt_def, armv9_p4Theory.HaveInt8MatMulExt_def] execute_rules

val (_, EXPAND_EXECUTE_TAC) = execution_tactics execute_rules

val dot_loops = map (fn k =>
  let val count = funpow k numSyntax.mk_suc numSyntax.zero_tm in
    REWRITE_CONV [simd_dot_lanes, CONJUNCT1 dot_lanes_def]
      ``dot_lanes ^count un um T index n m d``
    |> SIMP_RULE numeric_ss []
  end) [2,4]

val byte_sum =
  REWRITE_CONV [simd_byte_products, CONJUNCT1 byte_products_def,
                integer_wordTheory.i2w_0, wordsTheory.WORD_ADD_0]
    ``(acc:word32) + i2w (byte_products ^(funpow 4 numSyntax.mk_suc numSyntax.zero_tm) un um i j n m)``
  |> SIMP_RULE numeric_ss []

Theorem by_element_dot:
  (opc = 14w ∨ (opc = 15w ∧ ¬u)) ∧ by_element_ok F q u size opc ⇒
  asl_sim_full (SimdByElement F q u size l mbit rm opc h d n)
Proof
  DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) >>
  Cases_on `q` >> Cases_on `u` >> wordsLib.Cases_on_word_value `size` >>
  gvs[by_element_ok_def] >>
  INDEX_CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[by_element_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [aslLemmasTheory.add_vec_int_word, GSYM integer_wordTheory.word_i2w_add] >>
    READ_FEATURES_TAC [simd_dotprod_enabled, simd_i8mm_enabled] >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC dot_loops >>
    simp_tac value_ss (byte_sum :: lane_extracts @ lane_ints @
      [aslMemLemmasTheory.w2w_w2w_wide, word_or_ac,
       GSYM integer_wordTheory.word_i2w_add,
       AC wordsTheory.WORD_ADD_COMM wordsTheory.WORD_ADD_ASSOC,
       wordsTheory.w2w_id, integer_wordTheory.i2w_0, wordsTheory.WORD_ADD_0])))
QED
