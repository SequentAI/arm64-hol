Theory aslSimSimdLanes
Ancestors arm64Simd
Libs wordsLib

Theorem simd_insert_low:
  word_modify (λi. COND (i ≤ h) ((v:α word) ' i)) (old:β word) =
  bit_field_insert h 0 v old
Proof
  simp[wordsTheory.bit_field_insert_def]
QED

Theorem simd_elem_extract:
  dimindex(:α) ≤ 64 ∧ dimindex(:β) ≤ 128 ∧
  dimindex(:α) * k + dimindex(:α) ≤ dimindex(:β) ⇒
  (w2w (((dimindex(:α) * k + dimindex(:α) - 1) ><
         (dimindex(:α) * k)) (v:β word) : α word) : word64) =
  elem (dimindex(:α)) k (w2w v)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  Cases_on `x < dimindex(:α)` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [elem_def, wordsTheory.w2w, wordsTheory.word_extract_def, wordsTheory.word_bits_def,
     wordsTheory.word_lsr_def, wordsTheory.word_and_def, simd_lane_mask_def] >>
  PURE_REWRITE_TAC [GSYM wordsTheory.word_sub_def] >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.SHIFT_1_SUB_1]
QED

Theorem simd_mask_bit[local]:
  i < 128 ⇒ ((simd_lane_mask n) ' i ⇔ i < n)
Proof
  PURE_REWRITE_TAC [simd_lane_mask_def] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss) [wordsTheory.SHIFT_1_SUB_1]
QED

Theorem simd_put_lane:
  dimindex(:α) ≤ 64 ⇒
  put_lane (dimindex(:α)) k (w2w (v:α word)) = w2w v << (dimindex(:α) * k)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  `x - k * dimindex(:α) < 128` by decide_tac >>
  Cases_on `dimindex(:α) * k ≤ x` >>
  Cases_on `x - dimindex(:α) * k < dimindex(:α)` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [put_lane_def, wordsTheory.word_lsl_def, wordsTheory.word_and_def,
     wordsTheory.w2w, simd_mask_bit]
QED

Theorem simd_put_lane_low:
  dimindex(:α) ≤ 64 ⇒
  put_lane (dimindex(:α)) 0 v = w2w (w2w (v:word64) : α word)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  Cases_on `x < dimindex(:α)` >>
  asm_simp_tac (srw_ss () ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [put_lane_def, wordsTheory.SHIFT_ZERO, wordsTheory.word_and_def,
     wordsTheory.w2w, simd_mask_bit]
QED
