Theory aslSimSimdByElementHigh
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec aslSimSimdRdm arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib wordsLib

open aslSimSimdLib aslSimSimdThreeSameLib aslSimSimdByElementLib
open armv9_p30Theory armv9_p31Theory

val execute_rules =
  [execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd_def]

val DECODE_TAC = decode_tactic [armv9_p4Theory.HaveQRDMLAHExt_def] execute_rules

val (_, EXPAND_EXECUTE_TAC) = execution_tactics execute_rules

Theorem by_element_high:
  (opc = 12w ∨ opc = 13w) ∧ by_element_ok scalar q F size opc ⇒
  asl_sim_both (SimdByElement scalar q F size l mbit rm opc h d n)
Proof
  rewrite_tac [Once CONJ_COMM] >>
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) >>
  Cases_on `scalar` >> Cases_on `q` >> wordsLib.Cases_on_word_value `size` >>
  fs[by_element_ok_def] >>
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
    VALUE_TAC [three_same_elem_def, saturate_def] >>
    FINISH_VALUE_TAC []))
QED

Theorem by_element_rdm:
  (opc = 13w ∨ opc = 15w) ∧ by_element_ok scalar q T size opc ⇒
  asl_sim_full (SimdByElement scalar q T size l mbit rm opc h d n)
Proof
  rewrite_tac [Once CONJ_COMM] >>
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) >>
  Cases_on `scalar` >> Cases_on `q` >> wordsLib.Cases_on_word_value `size` >>
  fs[by_element_ok_def] >>
  INDEX_CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[by_element_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC shl_rules >>
    READ_FEATURES_TAC [simd_rdm_enabled] >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC [] >>
    FINISH_VALUE_TAC (map (at_width simd_rdm_elem) [16,32])))
QED
