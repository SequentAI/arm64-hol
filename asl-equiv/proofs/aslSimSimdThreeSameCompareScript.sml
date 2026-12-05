Theory aslSimSimdThreeSameCompare
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib intLib blastLib

open aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib
open armv9_p25Theory armv9_p30Theory armv9_p31Theory

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single_def]

Theorem test_zero_extend[local]:
  dimindex(:α) ≤ 64 ⇒
  ((w2w (a:α word):word64) = w2w b ⇔ a = b) ∧
  ((w2w a:word64) && w2w b = 0w ⇔ a && b = 0w)
Proof
  strip_tac >>
  `∀(x:α word) y. ((w2w x:word64) = w2w y) ⇔ x = y` by
    (rpt gen_tac >> eq_tac >> simp[] >>
     disch_then (mp_tac o AP_TERM ``w2w : word64 -> α word``) >>
     asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss)
       [aslMemLemmasTheory.w2w_w2w_wide, wordsTheory.w2w_id]) >>
  simp[wordsTheory.WORD_w2w_OVER_BITWISE] >>
  first_x_assum (qspecl_then [`a && b`, `0w`] mp_tac) >>
  simp[wordsTheory.w2w_0]
QED

val test_rules = List.concat (map (fn width =>
  [at_width test_zero_extend width, at_width test_mask_cast width]) lane_widths)

Theorem three_same_compare:
  opc = 6w ∨ opc = 7w ∨ opc = 17w ⇒
  asl_sim_both (SimdThreeSame scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [armv9_p1Theory.IsZero_def, sail2_operators_mwordsTheory.and_vec_def,
              wordsTheory.word_len_def] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC test_rules))
QED

Theorem three_same_min_max:
  opc = 12w ∨ opc = 13w ⇒
  asl_sim_both (SimdThreeSame scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC min_max_rules))
QED
