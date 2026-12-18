Theory aslSimSimdArith
Ancestors aslLemmas arm64Simd integer_word
Libs intLib wordsLib

Theorem asl_int_word:
  asl_Int (x:α word) u = returnS (if u then &w2n x else w2i x)
Proof
  Cases_on `u` >>
  simp[armv9_p1Theory.asl_Int_def, lemTheory.w2ui_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       wordsTheory.word_len_def, wordsTheory.DIMINDEX_GT_0, integerTheory.INT_GT,
       bind_return_fail]
QED

Theorem simd_pow2[local]:
  pow2 (&n) = &(2 ** n)
Proof
  simp[sail2_valuesTheory.pow2_def, sail2_valuesTheory.pow0_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_OF_NUM_POW]
QED

Theorem simd_signed_sat_q:
  (SignedSatQ x (&dimindex(:α)) : (regstate, α word # bool, exception) monadS) =
  returnS (i2w (saturate_int F (dimindex(:α)) x), saturate_int F (dimindex(:α)) x ≠ x)
Proof
  `&dimindex(:α) - 1 = &(dimindex(:α) - 1) : int` by
    (mp_tac (INST_TYPE [alpha |-> alpha] fcpTheory.DIMINDEX_GT_0) >> intLib.ARITH_TAC) >>
  simp[armv9_p3Theory.SignedSatQ_def, sail2_concurrency_interfaceTheory.bind_def,
       undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
       bind_return_fail, LET_THM, saturate_int_def, integerTheory.int_gt] >>
  simp[simd_pow2, REWRITE_RULE [ASSUME ``&dimindex(:α) - 1 = &(dimindex(:α) - 1):int``]
    integer_subrange_word] >>
  Cases_on `&(2 ** (dimindex(:α) - 1)) - 1 < (x:int)` >> simp[] >>
  Cases_on `(x:int) < -&(2 ** (dimindex(:α) - 1))` >> simp[] >>
  qmatch_goalsub_abbrev_tac `returnS (i2w y, _)` >>
  `x ≠ y` suffices_by simp[integerTheory.INT_LT, arithmeticTheory.EXP_POS] >>
  qunabbrev_tac `y` >> intLib.ARITH_TAC
QED

Theorem simd_unsigned_sat_q:
  (UnsignedSatQ x (&dimindex(:α)) : (regstate, α word # bool, exception) monadS) =
  returnS (i2w (saturate_int T (dimindex(:α)) x), saturate_int T (dimindex(:α)) x ≠ x)
Proof
  `&dimindex(:α) - 1 = &(dimindex(:α) - 1) : int` by
    (mp_tac (INST_TYPE [alpha |-> alpha] fcpTheory.DIMINDEX_GT_0) >> intLib.ARITH_TAC) >>
  simp[armv9_p3Theory.UnsignedSatQ_def, sail2_concurrency_interfaceTheory.bind_def,
       undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
       bind_return_fail, LET_THM, saturate_int_def, integerTheory.int_gt] >>
  simp[simd_pow2, REWRITE_RULE [ASSUME ``&dimindex(:α) - 1 = &(dimindex(:α) - 1):int``]
    integer_subrange_word] >>
  Cases_on `&(2 ** dimindex(:α)) - 1 < (x:int)`
  >- (`(x:int) ≠ &(2 ** dimindex(:α)) - 1` by intLib.ARITH_TAC >> simp[]) >>
  Cases_on `(x:int) < 0` >> simp[] >>
  `(x:int) ≠ 0` by intLib.ARITH_TAC >> simp[]
QED

Theorem simd_sat_q:
  (SatQ x (&dimindex(:α)) u : (regstate, α word # bool, exception) monadS) =
  returnS (i2w (saturate_int u (dimindex(:α)) x), saturate_int u (dimindex(:α)) x ≠ x)
Proof
  `(0:int) ≤ &dimindex(:α) - 1` by
    (mp_tac (INST_TYPE [alpha |-> alpha] fcpTheory.DIMINDEX_GT_0) >> intLib.ARITH_TAC) >>
  Cases_on `u` >>
  simp[armv9_p3Theory.SatQ_def, armv9_p1Theory.id_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.undefined_bool0_def,
       bind_return_fail, LET_THM, pairTheory.ELIM_UNCURRY, simd_unsigned_sat_q, simd_signed_sat_q]
QED

Theorem simd_w2i_saturate:
  w2i (i2w (saturate_int F (dimindex(:α)) x) : α word) =
  saturate_int F (dimindex(:α)) x
Proof
  irule integer_wordTheory.w2i_i2w >>
  simp[saturate_int_def, integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MIN_def] >>
  rw[] >>
  `(0:int) < &(2 ** (dimindex(:α) - 1))` by simp[integerTheory.INT_LT, arithmeticTheory.EXP_POS] >>
  intLib.ARITH_TAC
QED

Theorem simd_signed_saturate_idem:
  saturate_int F n (saturate_int F n x) = saturate_int F n x
Proof
  simp[saturate_int_def, LET_THM] >>
  qabbrev_tac `p = (&(2 ** (n - 1)) : int)` >>
  `0 < p` by simp[Abbr `p`, integerTheory.INT_LT, arithmeticTheory.EXP_POS] >>
  `¬(p - 1 < -p)` by intLib.ARITH_TAC >>
  Cases_on `p - 1 < x` >> Cases_on `x < -p` >>
  asm_simp_tac bool_ss [integerTheory.INT_LT_REFL]
QED

Theorem div_two_div[local]:
  (0:int) < p ⇒ (x / 2) / p = x / (2 * p)
Proof
  strip_tac >>
  `p ≠ 0 ∧ ¬(p < 0) ∧ ¬(2 * p < 0)` by intLib.ARITH_TAC >>
  mp_tac (Q.SPEC `x:int` (MP (Q.SPEC `2:int` integerTheory.INT_DIVISION)
    (EQT_ELIM (EVAL ``(2:int) ≠ 0``)))) >>
  mp_tac (Q.SPEC `x / 2:int` (MP (Q.SPEC `p:int` integerTheory.INT_DIVISION)
    (ASSUME ``(p:int) ≠ 0``))) >>
  simp[] >> rpt strip_tac >>
  sym_tac >> irule integerTheory.INT_DIV_UNIQUE >>
  qexists_tac `2 * ((x / 2) % p) + x % 2` >>
  simp_tac bool_ss [ASSUME ``¬(2 * (p:int) < 0)``] >> conj_tac >-
    (qpat_x_assum `x = _` (CONV_TAC o LAND_CONV o REWR_CONV) >>
     qpat_x_assum `x / 2 = _` (fn th => CONV_TAC
       (LAND_CONV (RATOR_CONV (RAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))))) >>
     simp[integerTheory.INT_RDISTRIB, integerTheory.INT_ADD_ASSOC,
          AC integerTheory.INT_MUL_COMM integerTheory.INT_MUL_ASSOC]) >>
  intLib.ARITH_TAC
QED

Theorem simd_suc_int[local]:
  (&(SUC n):int) - 1 = &n ∧ (0:int) < &(SUC n)
Proof
  conj_tac >-
    (mp_tac (MATCH_MP integerTheory.INT_SUB (DECIDE ``1 ≤ SUC n``)) >>
     simp[DECIDE ``SUC n - 1 = n``]) >>
  simp[integerTheory.INT_LT]
QED

Theorem simd_shr_int:
  ∀v. shr_int v (&n) = v / &(2 ** n)
Proof
  Induct_on `n` >- simp[Once sail2_valuesAuxiliaryTheory.shr_int_rw] >>
  gen_tac >>
  ONCE_REWRITE_TAC [sail2_valuesAuxiliaryTheory.shr_int_rw] >>
  asm_simp_tac bool_ss [simd_suc_int, integerTheory.int_gt, arithmeticTheory.EXP,
                       GSYM integerTheory.INT_MUL] >>
  irule div_two_div >>
  simp[integerTheory.INT_LT, arithmeticTheory.EXP_POS]
QED

Theorem simd_shl_int:
  shl_int v (&n) = v * &(2 ** n)
Proof
  Induct_on `n` >- simp[Once sail2_valuesAuxiliaryTheory.shl_int_rw] >>
  ONCE_REWRITE_TAC [sail2_valuesAuxiliaryTheory.shl_int_rw] >>
  asm_simp_tac bool_ss [simd_suc_int, integerTheory.int_gt, arithmeticTheory.EXP,
                       GSYM integerTheory.INT_MUL] >>
  simp_tac bool_ss [AC integerTheory.INT_MUL_COMM integerTheory.INT_MUL_ASSOC]
QED

Theorem simd_rshr:
  0 < n ⇒ RShr v (&n) do_round = returnS (rshr do_round v n)
Proof
  strip_tac >>
  `&n - 1 = &(n - 1) : int` by intLib.ARITH_TAC >>
  Cases_on `do_round` >>
  simp[armv9_p2Theory.RShr_def, rshr_def, int_shr_def, simd_shr_int,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       bind_return_fail, integerTheory.int_gt, integerTheory.INT_LT,
       simd_shl_int]
QED

Theorem simd_shl_int_general:
  shl_int_general v (&n) = v * &(2 ** n)
Proof
  simp[armv9_p1Theory.shl_int_general_def, integerTheory.int_ge, integerTheory.INT_LE,
       simd_shl_int]
QED

Theorem diff_abs:
  ABS (x - y) = if x < y then y - x else x - y
Proof
  simp[integerTheory.INT_ABS, integerTheory.INT_LT_SUB_RADD,
       integerTheory.INT_NEG_SUB, integerTheory.INT_ADD_LID]
QED

Theorem reduce_limit:
  (if y < (x:int) then y else x) = int_min x y ∧
  (if x < y then y else x) = max_int x y
Proof
  rw[integerTheory.INT_MIN, armv9_p1Theory.max_int_def] >>
  intLib.ARITH_TAC
QED

Theorem simd_i2w_sub =
  Q.SPECL [`x - y:int`, `y:int`] integer_wordTheory.word_i2w_add
  |> REWRITE_RULE [GSYM wordsTheory.WORD_EQ_SUB_LADD, integerTheory.INT_SUB_ADD]
