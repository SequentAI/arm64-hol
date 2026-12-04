Theory aslSimSimdPoly
Ancestors aslLemmas arm64Crypto words arithmetic list
Libs wordsLib

Theorem poly_bit_lsr[local]:
  word_bit k ((v >>> shift) : α word) ⇔ word_bit (k + shift) v
Proof
  Cases_on `k < dimindex(:α)` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss) [word_bit_thm, word_lsr_def] >>
  `k + shift < dimindex(:α) ⇒ k < dimindex(:α)` by decide_tac >>
  gs[]
QED

Theorem poly_bit_w2w[local]:
  word_bit k (w2w (v : α word) : β word) ⇔
  k < dimindex(:β) ∧ word_bit k v
Proof
  Cases_on `k < dimindex(:β)` >> simp[word_bit_thm, w2w, fcpTheory.FCP_BETA]
QED

Theorem poly_bit_one[local]:
  word_bit k (1w : word128) ⇔ k = 0
Proof
  qspecl_then [`k`, `1`] mp_tac bitTheory.BIT_EXP_SUB1 >>
  simp[word_bit_n2w] >> decide_tac
QED

Theorem poly_bit_xor[local]:
  word_bit k (u ?? v : α word) ⇔ (word_bit k u ⇎ word_bit k v)
Proof
  Cases_on `k < dimindex(:α)` >>
  simp[word_bit_thm, word_xor_def, fcpTheory.FCP_BETA, EQ_SYM_EQ]
QED

Theorem poly_low_bit[local]:
  (w2w (a:word64) : word128) =
  (if word_bit 0 a then 1w else 0w) ?? ((w2w (a >>> 1) : word128) << 1)
Proof
  simp[GSYM WORD_EQ] >> rpt strip_tac >>
  `word_bit x ((if word_bit 0 a then 1w else 0w) : word128) ⇔
   x = 0 ∧ word_bit 0 a` by (Cases_on `word_bit 0 a` >> simp[poly_bit_one]) >>
  Cases_on `x = 0` >- simp[poly_bit_xor, poly_bit_w2w, word_bit_lsl] >>
  `x - 1 + 1 = x ∧ x - 1 < 128 ∧ 1 ≤ x` by decide_tac >>
  simp[poly_bit_xor, poly_bit_w2w, word_bit_lsl, poly_bit_lsr]
QED

Theorem clmul_lsr[local]:
  clmul (SUC n) a b =
  (if word_bit 0 b then w2w a else 0w) ?? (clmul n a (b >>> 1) << 1)
Proof
  Induct_on `n` >- simp[clmul_def, ZERO_SHIFT, SHIFT_ZERO] >>
  ONCE_REWRITE_TAC [clmul_def] >>
  Cases_on `word_bit (SUC n) b` >>
  fs[poly_bit_lsr, ADD1, WORD_XOR_ASSOC, GSYM LSL_BITWISE,
     ZERO_SHIFT, LSL_ADD]
QED

Theorem poly_shift_low_bit[local]:
  ∀a n. (w2w (a:word64) : word128) << n =
    (if word_bit 0 a then 1w << n else 0w) ??
    (((w2w (a >>> 1) : word128) << n) << 1)
Proof
  rpt gen_tac >>
  simp[Once poly_low_bit, GSYM LSL_BITWISE, LSL_ADD,
       AC ADD_COMM ADD_ASSOC] >>
  Cases_on `word_bit 0 a` >> simp[ZERO_SHIFT]
QED

Theorem clmul_split_first[local]:
  clmul n a b =
  (if word_bit 0 a then clmul n 1w b else 0w) ?? (clmul n (a >>> 1) b << 1)
Proof
  Induct_on `n` >- simp[clmul_def, ZERO_SHIFT] >>
  ONCE_REWRITE_TAC [clmul_def] >>
  Cases_on `word_bit n b` >-
    (qspecl_then [`a`, `n`] assume_tac poly_shift_low_bit >>
     Cases_on `word_bit 0 a` >>
     simp[GSYM LSL_BITWISE, ZERO_SHIFT] >>
     simp[AC WORD_XOR_COMM WORD_XOR_ASSOC]) >>
  Cases_on `word_bit 0 a` >> simp[ZERO_SHIFT]
QED

Theorem poly_lsr_tail[local]:
  w >>> SUC n = 0w ⇒ (w >>> 1) >>> n = 0w
Proof
  simp[LSR_ADD, ADD1, AC ADD_COMM ADD_ASSOC]
QED

Theorem clmul_one[local]:
  ∀b. b >>> n = 0w ⇒ clmul n 1w b = w2w b
Proof
  Induct_on `n` >- simp[clmul_def, SHIFT_ZERO] >>
  rpt strip_tac >>
  `(b >>> 1) >>> n = 0w` by metis_tac[poly_lsr_tail] >>
  `clmul n 1w (b >>> 1) = w2w (b >>> 1)` by metis_tac[] >>
  simp[clmul_lsr] >> sym_tac >>
  ONCE_REWRITE_TAC [WORD_XOR_COMM] >> irule poly_low_bit
QED

Theorem clmul_comm_at_width:
  ∀a b. a >>> n = 0w ∧ b >>> n = 0w ⇒ clmul n a b = clmul n b a
Proof
  Induct_on `n` >- simp[clmul_def] >> rpt strip_tac >>
  `(a >>> 1) >>> n = 0w ∧ (b >>> 1) >>> n = 0w` by metis_tac[poly_lsr_tail] >>
  `clmul n (a >>> 1) (b >>> 1) = clmul n (b >>> 1) (a >>> 1)` by metis_tac[] >>
  ONCE_REWRITE_TAC [clmul_lsr] >>
  ONCE_REWRITE_TAC [clmul_split_first] >>
  asm_simp_tac bool_ss [clmul_one] >>
  qspec_then `a` assume_tac (GEN_ALL poly_low_bit) >>
  qspec_then `b` assume_tac (GEN_ALL poly_low_bit) >>
  Cases_on `word_bit 0 a` >> Cases_on `word_bit 0 b` >>
  simp[GSYM LSL_BITWISE, ZERO_SHIFT] >>
  simp[AC WORD_XOR_COMM WORD_XOR_ASSOC]
QED

Theorem poly_w2w_lsl[local]:
  dimindex(:β) ≤ dimindex(:α) ⇒
  (w2w ((v : α word) << n) : β word) = (w2w v : β word) << n
Proof
  simp[GSYM WORD_EQ, poly_bit_w2w, word_bit_lsl] >>
  rpt strip_tac >>
  `x < dimindex(:α) ∧ x - n < dimindex(:β)` by decide_tac >> simp[]
QED

Theorem poly_w2w_wide[local]:
  dimindex(:α) ≤ dimindex(:β) ⇒
  (w2w (w2w (v : α word) : β word) : γ word) = w2w v
Proof
  simp[GSYM WORD_EQ, poly_bit_w2w] >> rpt strip_tac >>
  Cases_on `x < dimindex(:α)` >>
  simp[word_bit_thm] >> decide_tac
QED

Theorem polymult_fold[local]:
  ∀n (a : α word) (b : δ word) (acc : β word).
    n ≤ dimindex(:α) ∧ n ≤ 64 ∧ dimindex(:δ) ≤ 64 ∧ dimindex(:β) ≤ 128 ⇒
    FOLDL
      (λout i. if (vec_of_bits [access_vec_dec a i] : word1) = 1w
               then xor_vec out (shiftl (w2w b : β word) i) else out)
      acc (GENLIST (λi. &i : int) n) =
    acc ?? w2w (clmul n (w2w b) (w2w a))
Proof
  Induct >- simp[clmul_def] >>
  rpt strip_tac >>
  `n < dimindex(:α) ∧ n ≤ dimindex(:α) ∧ n < 64 ∧ n ≤ 64` by decide_tac >>
  simp[Once GENLIST, SNOC_APPEND, rich_listTheory.FOLDL_APPEND, vec_of_bits_at] >>
  ONCE_REWRITE_TAC[clmul_def] >>
  simp[sail2_operators_mwordsTheory.xor_vec_def, sail2_operators_mwordsTheory.shiftl_def,
       sail2_operatorsTheory.shiftl_mword_def, sail2_valuesTheory.nat_of_int_def] >>
  Cases_on `word_bit n a` >>
  simp[poly_bit_w2w, GSYM WORD_w2w_OVER_BITWISE, poly_w2w_lsl, poly_w2w_wide,
       WORD_XOR_ASSOC]
QED

Theorem polynomial_mult_swapped[local]:
  dimindex(:α) ≤ 64 ∧ dimindex(:δ) ≤ 64 ∧ dimindex(:β) ≤ 128 ⇒
  (PolynomialMult (a : α word) (b : δ word) : β word) =
  w2w (clmul (dimindex(:α)) (w2w b) (w2w a))
Proof
  strip_tac >>
  `index_list 0 (&dimindex(:α) - 1) 1 = GENLIST (λi. &i) (dimindex(:α))` by
    (mp_tac (Q.SPEC `0` (Q.INST [`n` |-> `dimindex(:α)`] index_list_up)) >> simp[]) >>
  simp[armv9_p3Theory.PolynomialMult_def, LET_THM, word_len_def,
       armv9_p1Theory.Zeros_def, sail2_operators_mwordsTheory.zeros_def,
       sail2_operators_mwordsTheory.zero_extend_def, foreach_foldl, polymult_fold]
QED

Theorem poly_w2w_support[local]:
  ((w2w (v : α word) : β word) >>> dimindex(:α)) = 0w
Proof
  simp[GSYM WORD_EQ, poly_bit_lsr, poly_bit_w2w, word_bit_thm] >> decide_tac
QED

Theorem simd_polynomial_mult:
  (∀(a:word8) (b:word8). (PolynomialMult a b : word16) =
      w2w (clmul 8 (w2w a) (w2w b))) ∧
  (∀(a:word64) (b:word64). (PolynomialMult a b : word128) = clmul 64 a b)
Proof
  simp[polynomial_mult_swapped] >>
  conj_tac >> rpt gen_tac >-
    (AP_TERM_TAC >>
     irule clmul_comm_at_width >>
     simp[SIMP_RULE (srw_ss()) []
       (INST_TYPE [alpha |-> ``:8``, beta |-> ``:64``] poly_w2w_support)]) >>
  irule clmul_comm_at_width >> simp[LSR_LIMIT]
QED
