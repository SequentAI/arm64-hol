Theory aslSimSimdByElementWrapping
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib wordsLib

open aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib
open armv9_p30Theory

val execute_rules =
  [execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int_def,
   execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int_def]

val DECODE_TAC = decode_tactic [] execute_rules

val (_, EXPAND_EXECUTE_TAC) = execution_tactics execute_rules

Theorem by_element_wrapping:
  (opc = 0w ∨ opc = 4w ∨ opc = 8w) ∧ by_element_ok F q u size opc ⇒
  asl_sim_both (SimdByElement F q u size l mbit rm opc h d n)
Proof
  rewrite_tac [Once CONJ_COMM] >>
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) >>
  Cases_on `q` >> Cases_on `u` >> wordsLib.Cases_on_word_value `size` >>
  fs[by_element_ok_def] >>
  INDEX_CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[by_element_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [sail2_valuesTheory.int_of_mword_def] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC [] >>
    FINISH_VALUE_TAC (narrow_arithmetic_rules @
      [wordsTheory.w2w_id, aslMemLemmasTheory.w2w_w2w_wide, GSYM integer_wordTheory.word_i2w_mul,
       aslSimSimdArithTheory.simd_i2w_sub])))
QED
