Theory aslSimSimdByElementLong
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib wordsLib

open aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib
open armv9_p30Theory armv9_p31Theory

val execute_rules =
  [execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long_def,
   execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long_def,
   execute_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd_def]

val DECODE_TAC = decode_tactic [] execute_rules

val (_, EXPAND_EXECUTE_TAC) = execution_tactics execute_rules

Theorem by_element_long:
  (opc = 2w ∨ opc = 3w ∨ opc = 6w ∨ opc = 7w ∨ opc = 10w ∨ opc = 11w) ∧
  by_element_ok scalar q u size opc ⇒
  asl_sim_both (SimdByElement scalar q u size l mbit rm opc h d n)
Proof
  rewrite_tac [Once CONJ_COMM] >>
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) >>
  CASES_TAC >> fs[by_element_ok_def] >>
  INDEX_CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[by_element_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC [three_diff_elem_def, saturate_def] >>
    FINISH_VALUE_TAC (high_extracts @ lane_extracts @
      map (at_width aslSimSimdArithTheory.simd_w2i_saturate) [32,64] @
      [aslSimSimdArithTheory.simd_signed_saturate_idem,
       sail2_operators_mwordsTheory.sub_vec_def, sail2_valuesTheory.int_of_mword_def,
       lemTheory.w2ui_def, GSYM integer_wordTheory.word_i2w_add,
       aslSimSimdArithTheory.simd_i2w_sub])))
QED
