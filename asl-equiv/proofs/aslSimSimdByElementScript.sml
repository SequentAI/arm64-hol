Theory aslSimSimdByElement
Ancestors arm64Asl arm64Isa aslSimSimdByElementWrapping aslSimSimdByElementLong
          aslSimSimdByElementHigh aslSimSimdByElementDot
Libs wordsLib

Theorem asl_sim_simd_by_element_base:
  opc ≠ 14w ∧ opc ≠ 15w ∧ (u ⇒ opc ≠ 13w) ⇒
  asl_sim_both (SimdByElement scalar q u size l mbit rm opc h d n)
Proof
  strip_tac >>
  Cases_on `by_element_ok scalar q u size opc` >-
    (Cases_on `scalar` >> Cases_on `u` >> wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (asm_simp_tac (srw_ss()) [by_element_wrapping, by_element_long, by_element_high] >>
       fs[by_element_ok_def]))) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED

val base_full = DISCH_ALL (CONJUNCT2 (REWRITE_RULE [asl_sim_both_def]
  (UNDISCH (SPEC_ALL asl_sim_simd_by_element_base))))

Theorem asl_sim_simd_by_element:
  asl_sim_full (SimdByElement scalar q u size l mbit rm opc h d n)
Proof
  Cases_on `by_element_ok scalar q u size opc` >-
    (Cases_on `scalar` >> Cases_on `u` >> wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (asm_simp_tac (srw_ss()) [base_full, by_element_rdm, by_element_dot] >>
       fs[by_element_ok_def]))) >>
  simp[asl_sim_full_def, encode_def]
QED
