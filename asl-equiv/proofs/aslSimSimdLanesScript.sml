Theory aslSimSimdLanes
Ancestors arm64Simd integer_word aslSimCryptoLemmas aslMemLemmas aslSimSimdArith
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

Theorem simd_mask_bit:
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

Theorem simd_extract_zext:
  dimindex(:α) = SUC h ∧ dimindex(:α) ≤ 128 ⇒
  (h -- 0) (w2w (v:α word):word128) = w2w v
Proof
  strip_tac >>
  PURE_REWRITE_TAC [wordsTheory.WORD_BITS_EXTRACT] >>
  `(h -- 0) v = v` by (irule wordsTheory.WORD_ALL_BITS >> decide_tac) >>
  `((h >< 0) (w2w (v:α word):word128):word128) = (h >< 0) v` by
    (irule wordsTheory.word_extract_w2w >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[wordsTheory.word_extract_def]
QED

Theorem elem_int_word:
  dimindex(:α) ≤ 64 ⇒
  elem_int u (dimindex(:α)) (w2w (x:α word)) = (if u then &w2n x else w2i x)
Proof
  strip_tac >>
  `word_bit (dimindex(:α) - 1) (w2w x : word64) = word_msb x` by
    (asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
       [wordsTheory.word_msb, wordsTheory.word_bit_def, wordsTheory.w2w,
        DECIDE ``0 < (d:num) ∧ d ≤ 64 ⇒ d - 1 < 64 ∧ d - 1 < d``, wordsTheory.DIMINDEX_GT_0]) >>
  Cases_on `u` >>
  asm_simp_tac (srw_ss()) [elem_int_def, wordsTheory.w2n_w2w, wordsTheory.dimword_def,
                           integer_wordTheory.w2i_eq_w2n] >>
  Cases_on `x` >>
  simp[wordsTheory.word_msb_n2w_numeric] >>
  Cases_on `n < INT_MIN(:α)` >> fs[]
QED

Theorem simd_extract_low:
  hi < dimindex(:β) ∧ dimindex(:β) ≤ dimindex(:γ) ⇒
  ((hi >< lo) (w2w (v:γ word):β word):α word) = (hi >< lo) v
Proof
  strip_tac >>
  REWRITE_TAC [wordsTheory.WORD_w2w_EXTRACT] >>
  simp_tac (bool_ss ++ numSimps.ARITH_ss)
    [wordsTheory.WORD_EXTRACT_COMP_THM, arithmeticTheory.ADD_0] >>
  `MIN (dimindex(:γ) - 1) (MIN hi (MIN (dimindex(:γ) - 1) (dimindex(:β) - 1))) = hi`
    by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  asm_rewrite_tac []
QED

Theorem simd_insert_all:
  word_modify (λi. COND (i ≤ dimindex(:α) - 1) ((v:α word) ' i)) (old:α word) = v
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_modify_def, fcpTheory.DIMINDEX_GT_0,
     DECIDE ``(0:num) < n ∧ i < n ⇒ i ≤ n - 1``]
QED

Theorem simd_put_lane_widen:
  dimindex(:α) ≤ 64 ⇒
  put_lane (dimindex(:α)) k x = (w2w (w2w x : α word) << (dimindex(:α) * k))
Proof
  strip_tac >>
  drule (simd_put_lane_low |> SIMP_RULE bool_ss
    [put_lane_def, arithmeticTheory.MULT_CLAUSES, wordsTheory.SHIFT_ZERO]) >>
  strip_tac >>
  asm_simp_tac bool_ss [put_lane_def]
QED

Theorem simd_concat_low_half:
  (((v:word64) @@ (w2w d:word64)):word128) =
  (d && simd_lane_mask 64) || ((w2w v:word128) << 64)
Proof
  simp[simd_lane_mask_def] >>
  blastLib.BBLAST_TAC
QED

Theorem simd_insert_whole_word:
  bit_field_insert (dimindex(:α) - 1) 0 (v:α word) (r:α word) = v
Proof
  simp[GSYM simd_insert_low, simd_insert_all]
QED

Theorem extract_disjoint_insert:
  h < lo ∨ hi < l ⇒
  ((h >< l) (bit_field_insert hi lo (v:α word) (r:β word)):γ word) = (h >< l) r
Proof
  PURE_REWRITE_TAC [wordsTheory.bit_field_insert_def] >>
  ACCEPT_TAC
    (INST [``base:num`` |-> ``lo:num``, ``top:num`` |-> ``hi:num``,
           ``x:β word`` |-> ``r:β word``,
           ``f:num -> bool`` |-> ``λi. (v:α word) ' (i - lo)``]
      (INST_TYPE [alpha |-> ``:β``, beta |-> ``:γ``] (SPEC_ALL crypto_extract_disjoint))
     |> CONV_RULE (DEPTH_CONV BETA_CONV))
QED

Theorem test_mask_cast:
  dimindex(:α) ≤ 64 ⇒
  (w2w (if c then ¬(0w:word64) else 0w):α word) =
    if c then ¬0w else 0w
Proof
  strip_tac >> Cases_on `c` >> simp[wordsTheory.w2w_0] >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
    [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def, wordsTheory.w2w,
     wordsTheory.word_1comp_def, wordsTheory.word_0] >>
  rpt strip_tac >> `x < 64` by decide_tac >> simp[wordsTheory.WORD_NEG_1_T]
QED

Theorem narrow_select:
  dimindex(:α) ≤ 64 ⇒
  (w2w (if c then w2w (a:α word) else (w2w b:word64)):α word) =
  if c then a else b
Proof
  Cases_on `c` >> simp[aslMemLemmasTheory.w2w_w2w_wide]
QED

Theorem narrow_word_arithmetic:
  dimindex(:α) ≤ 64 ⇒
  ∀a b:word64.
    (w2w (a + b):α word) = w2w a + w2w b ∧
    (w2w (a - b):α word) = w2w a - w2w b ∧
    (w2w (a * b):α word) = w2w a * w2w b
Proof
  strip_tac >>
  `∀x y:int.
    (w2w ((i2w x:word64) + i2w y):α word) = i2w x + i2w y ∧
    (w2w ((i2w x:word64) - i2w y):α word) = i2w x - i2w y ∧
    (w2w ((i2w x:word64) * i2w y):α word) = i2w x * i2w y` by
    simp[integer_wordTheory.word_i2w_add, GSYM aslSimSimdArithTheory.simd_i2w_sub,
         integer_wordTheory.word_i2w_mul, integer_wordTheory.w2w_i2w] >>
  `∀w:word64. (i2w (w2i w):α word) = w2w w` by
    (gen_tac >>
     mp_tac (Q.SPEC `w2i (w:word64)` (INST_TYPE [beta |-> ``:64``] integer_wordTheory.w2w_i2w)) >>
     asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss) [integer_wordTheory.i2w_w2i] >>
     disch_then (ACCEPT_TAC o SYM)) >>
  rpt gen_tac >>
  qpat_x_assum `∀x y:int. _` (qspecl_then [`w2i a`, `w2i b`] mp_tac) >>
  asm_simp_tac bool_ss [integer_wordTheory.i2w_w2i]
QED
