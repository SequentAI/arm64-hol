Theory aslSimSimdThreeSameLogic
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib blastLib

open aslSimSimdLib aslSimSimdThreeSameLib

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor_def]

val logical_rules =
  [sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.or_vec_def,
   sail2_operators_mwordsTheory.xor_vec_def, armv9_typesTheory.VBitOp_case_def,
   armv9_typesTheory.LogicalOp_case_def]

Theorem three_same_logical:
  asl_sim_both (SimdThreeSame scalar q u size 3w d n m)
Proof
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC logical_rules >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [logical_elem_def] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC [] >>
    blastLib.BBLAST_TAC))
QED
