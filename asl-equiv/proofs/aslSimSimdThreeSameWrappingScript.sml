Theory aslSimSimdThreeSameWrapping
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdPoly aslSimSimdVec arm64Asl arm64Crypto arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib intLib blastLib

open aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib
open armv9_p25Theory armv9_p30Theory armv9_p31Theory

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [execute_aarch64_instrs_vector_arithmetic_binary_uniform_diff_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum_def,
   execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product_def]

val wrapping_rules = narrow_arithmetic_rules @
  [aslMemLemmasTheory.w2w_w2w_wide, GSYM integer_wordTheory.word_i2w_mul,
   simd_i2w_sub]

Theorem polynomial_byte[local]:
  ((7 >< 0) (PolynomialMult (a:word8) (b:word8):word16):word8) =
  w2w (w2w (clmul 8 (w2w a) (w2w b)):word64)
Proof
  simp[simd_polynomial_mult] >>
  blastLib.BBLAST_TAC
QED

Theorem three_same_wrapping:
  opc = 14w ∨ opc = 15w ∨ opc = 16w ∨ opc = 18w ∨ opc = 19w ⇒
  asl_sim_both (SimdThreeSame scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC [sail2_valuesTheory.int_of_mword_def] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC (wordsTheory.w2w_id :: polynomial_byte :: wrapping_rules)))
QED
