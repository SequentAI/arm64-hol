Theory aslSimCryptoSm
Ancestors aslSimCryptoLemmas arm64Crypto arm64Isa arm64Asl
Libs aslSimCryptoLib wordsLib

open aslSimCryptoLib

val _ = aslEvalLib.rounds_per_step := 1

Theorem sm3_lane_imm[local]:
  ((32 * w2n (imm:word2) + 31 >< 32 * w2n imm) (v:word128) : word32) =
  lane32 (w2n imm) v
Proof
  wordsLib.Cases_on_word_value `imm` >>
  simp[crypto_lane_extract]
QED

Theorem sm3_lane_high[local]:
  (if (&(32 * w2n (imm:word2)) : int) + 32 - 1 < 0 then 0
   else Num (ABS (&(32 * w2n imm) + 32 - 1))) = 32 * w2n imm + 31
Proof
  wordsLib.Cases_on_word_value `imm` >>
  simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss) []
QED

Theorem asl_sim_sm3tt1a[local]:
  asl_sim_both (Sm3Tt 0w imm d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [sm3_tt_def, rol32_def, LET_THM, crypto_lane_extract,
    crypto_insert_lanes32, wordsTheory.EXTRACT_ALL_BITS, bitstringTheory.word_ror_alt,
    sm3_lane_high, sm3_lane_imm,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM,
    AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM,
    wordsTheory.WORD_AND_COMM]
QED


Theorem asl_sim_sm3tt1b[local]:
  asl_sim_both (Sm3Tt 1w imm d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [sm3_tt_def, rol32_def, LET_THM, crypto_lane_extract,
    crypto_insert_lanes32, wordsTheory.EXTRACT_ALL_BITS, bitstringTheory.word_ror_alt,
    sm3_lane_high, sm3_lane_imm,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM,
    AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM,
    wordsTheory.WORD_AND_COMM]
QED


Theorem asl_sim_sm3tt2a[local]:
  asl_sim_both (Sm3Tt 2w imm d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [sm3_tt_def, rol32_def, LET_THM, crypto_lane_extract,
    crypto_insert_lanes32, wordsTheory.EXTRACT_ALL_BITS, bitstringTheory.word_ror_alt,
    sm3_lane_high, sm3_lane_imm,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM,
    AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM,
    wordsTheory.WORD_AND_COMM]
QED


Theorem asl_sim_sm3tt2b[local]:
  asl_sim_both (Sm3Tt 3w imm d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [sm3_tt_def, rol32_def, LET_THM, crypto_lane_extract,
    crypto_insert_lanes32, wordsTheory.EXTRACT_ALL_BITS, bitstringTheory.word_ror_alt,
    sm3_lane_high, sm3_lane_imm,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM,
    AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM,
    wordsTheory.WORD_AND_COMM]
QED


Theorem asl_sim_sm3_tt:
  asl_sim_both (Sm3Tt opc imm d n m)
Proof
  wordsLib.Cases_on_word_value `opc` >>
  simp[asl_sim_sm3tt1a, asl_sim_sm3tt1b, asl_sim_sm3tt2a, asl_sim_sm3tt2b]
QED
