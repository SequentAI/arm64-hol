Theory aslSimSimdThreeSameArith
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib intLib blastLib

open aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib
open armv9_p25Theory armv9_p30Theory armv9_p31Theory

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd_def]

Theorem three_same_halving:
  opc = 0w ∨ opc = 2w ∨ opc = 4w ⇒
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
    FINISH_VALUE_TAC []))
QED

Theorem three_same_saturating:
  opc = 1w ∨ opc = 5w ∨ opc = 22w ⇒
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
    FINISH_VALUE_TAC []))
QED
