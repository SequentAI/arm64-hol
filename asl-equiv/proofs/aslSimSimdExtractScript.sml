Theory aslSimSimdExtract
Ancestors aslSimCryptoLemmas arm64Simd arm64Isa arm64Asl aslLemmas
          aslMemLemmas sail2_valuesAuxiliary
Libs aslSimCryptoLib aslMemLib wordsLib intLib

open aslSimCryptoLib

Theorem ext_position[local]:
  shl_int x 3 = 8 * x
Proof
  simp[Once shl_int_rw] >> simp[Once shl_int_rw] >>
  simp[Once shl_int_rw] >> simp[Once shl_int_rw] >>
  intLib.ARITH_TAC
QED

val _ = use_crypto_equations [ext_position]

Theorem ext_high_bit[local]:
  (word_bit 3 (imm:word4) ⇔ 8 ≤ w2n imm) ∧
  (((3 >< 3) imm : word1) = 1w ⇔ 8 ≤ w2n imm) ∧
  (imm ' 3 ⇔ 8 ≤ w2n imm)
Proof
  wordsLib.Cases_on_word_value `imm` >> EVAL_TAC
QED

Theorem ext_slice_indices[local]:
  Num (ABS (&k + 64 - 1)) = k + 63 ∧
  Num (ABS (&k + 128 - 1)) = k + 127 ∧
  ¬(&k + 64 - 1 < 0i) ∧ ¬(&k + 128 - 1 < 0i)
Proof
  `(&k + 64 - 1 : int) = &(k + 63) ∧ (&k + 128 - 1 : int) = &(k + 127)` by
    (simp[integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  asm_simp_tac (srw_ss()) [integerTheory.INT_ABS_NUM, integerTheory.INT_LT]
QED

Theorem ext_slice_guard[local]:
  w2n (imm:word4) < 8 ⇒ &(8 * w2n imm) + 64 - 1 < 128i
Proof
  strip_tac >>
  `&(8 * w2n imm) < 64i` by (simp[integerTheory.INT_LT] >> decide_tac) >>
  intLib.ARITH_TAC
QED

Theorem ext_slice[local]:
  FINITE (UNIV:α set) ∧ dimindex(:β) = 2 * dimindex(:α) ∧ k < dimindex(:α) ⇒
  ((k + dimindex(:α) - 1 >< k) (((hi:α word) @@ (lo:α word)) : β word) : α word) =
    lo >>> k || hi << (dimindex(:α) - k)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `k + x < 2 * dimindex(:α)` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
     wordsTheory.word_concat_def, wordsTheory.word_join_def, fcpTheory.index_sum,
     wordsTheory.w2w, wordsTheory.word_lsl_def, wordsTheory.word_lsr_def,
     wordsTheory.word_or_def, wordsTheory.DIMINDEX_GT_0, LET_THM] >>
  Cases_on `x + k < dimindex(:α)` >>
  full_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss) [wordsTheory.w2w] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem ext_low64[local]:
  v && simd_lane_mask 64 = w2w (w2w v : word64)
Proof
  REWRITE_TAC [EVAL ``simd_lane_mask 64``] >>
  blastLib.BBLAST_TAC
QED

Theorem ext_narrow[local]:
  (w2w (((w2w lo:word64) >>> k) || ((w2w hi:word64) << (64 - k))) : word128) =
  (((lo:word128) && simd_lane_mask 64) >>> k ||
   ((hi:word128) && simd_lane_mask 64) << (64 - k)) && simd_lane_mask 64
Proof
  PURE_REWRITE_TAC [ext_low64, GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  Cases_on `x < 64` >>
  Cases_on `k + x < 64` >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.word_lsl_def, wordsTheory.word_lsr_def,
     wordsTheory.word_or_def] >>
  Cases_on `k + x < 128` >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w]
QED

Theorem ext_value[local]:
  ((8 * w2n imm + 127 >< 8 * w2n imm)
     ((hi @@ lo) : 256 word) : word128) =
    simd_extract_value T imm lo hi ∧
  (w2n imm < 8 ⇒
   (w2w ((8 * w2n imm + 63 >< 8 * w2n imm)
      (((w2w hi : word64) @@ (w2w lo : word64)) : word128) : word64) : word128) =
      simd_extract_value F imm lo hi)
Proof
  `w2n (imm:word4) < 16` by
    (mp_tac (ISPEC ``imm:word4`` wordsTheory.w2n_lt) >>
     simp_tac (srw_ss() ++ wordsLib.SIZES_ss) []) >>
  REWRITE_TAC [simd_extract_value_def, LET_THM, COND_CLAUSES, GSYM ext_narrow] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  REWRITE_TAC [LET_THM, GSYM ext_narrow] >>
  conj_tac
  >- (`8 * w2n imm < 128` by decide_tac >>
      mp_tac (Q.INST [`k` |-> `8 * w2n (imm:word4)`]
        (INST_TYPE [alpha |-> ``:128``, beta |-> ``:256``] ext_slice)) >>
      asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
        [DECIDE ``(k:num) + 128 - 1 = k + 127``]) >>
  strip_tac >>
  `8 * w2n imm < 64` by decide_tac >>
  mp_tac (INST [``k:num`` |-> ``8 * w2n (imm:word4)``,
                ``hi:word64`` |-> ``w2w (hi:word128) : word64``,
                ``lo:word64`` |-> ``w2w (lo:word128) : word64``]
    (INST_TYPE [alpha |-> ``:64``, beta |-> ``:128``] ext_slice)) >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [DECIDE ``(k:num) + 64 - 1 = k + 63``]
QED

Theorem asl_sim_simd_extract:
  asl_sim_both (SimdExtract q d n m imm)
Proof
  Cases_on `q ∨ w2n (imm:word4) < 8` >>
  Cases_on `q` >>
  full_simp_tac bool_ss
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, simd_extract_ok_def] >>
  START_CRYPTO_TAC >>
  `w2n (imm:word4) < 16` by
    (mp_tac (ISPEC ``imm:word4`` wordsTheory.w2n_lt) >>
     simp_tac (srw_ss() ++ wordsLib.SIZES_ss) []) >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  asm_simp_tac bool_ss [ext_high_bit, word1_flag, GSYM arithmeticTheory.NOT_LESS] >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  asm_simp_tac bool_ss [ext_high_bit, word1_flag, GSYM arithmeticTheory.NOT_LESS] >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  asm_simp_tac bool_ss [ext_slice_guard] >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  asm_simp_tac bool_ss [ext_slice_guard] >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CRYPTO_VALUE_TAC [ext_slice_indices, ext_value, EL_LUPDATE_same, vreg_index_lt] >>
  REWRITE_TAC [w2w_vreg_low] >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [ext_slice_indices, ext_value, GSYM w2w_vreg_low,
                    aslMemLib.extract_w2w_64_128]
QED
