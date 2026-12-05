Theory aslSimSimdTwoMiscEstimate
Ancestors aslLemmas aslSimSimdArith arm64Simd sail2_valuesAuxiliary
Libs intLib wordsLib blastLib

Theorem rsqrt_guard_bound[local]:
  257 ≤ (a:num) ∧ 1022 ≤ b ⇒ ¬(a * (b + 1) * (b + 1) < 2 ** 28)
Proof
  strip_tac >>
  `1023 ≤ b + 1` by decide_tac >>
  `257 * 1023 * 1023 ≤ a * (b + 1) * (b + 1)`
    by (irule arithmeticTheory.LESS_MONO_MULT2 >>
        conj_tac >- (irule arithmeticTheory.LESS_MONO_MULT2 >> simp[]) >> simp[]) >>
  fs[] >> decide_tac
QED

Theorem rsqrt_while_search[local]:
  ∀fuel b. 257 ≤ a ∧ 512 ≤ b ∧ b ≤ 1022 ∧ 1022 ≤ b + fuel ⇒
    sail2_values$while (&b : int)
      (λx. &a * (x + 1) * (x + 1) < &((2:num) ** 28)) (λx. x + 1) =
      &(rsqrt_search fuel a b) ∧
    512 ≤ rsqrt_search fuel a b ∧ rsqrt_search fuel a b ≤ 1022
Proof
  Induct_on `fuel` >> rpt gen_tac >> strip_tac
  >- (
    `b = 1022` by decide_tac >> gvs[] >>
    `¬(a * (1022 + 1) * (1022 + 1) < 2 ** 28)` by simp[rsqrt_guard_bound] >>
    simp[Once sail2_valuesAuxiliaryTheory.while_rw, rsqrt_search_def,
         integerTheory.INT_ADD, integerTheory.INT_MUL, integerTheory.INT_LT]) >>
  Cases_on `a * (b + 1) * (b + 1) < 2 ** 28`
  >- (
    `b < 1022` by (CCONTR_TAC >> `1022 ≤ b` by decide_tac >> drule_all rsqrt_guard_bound >> simp[]) >>
    `512 ≤ b + 1 ∧ b + 1 ≤ 1022 ∧ 1022 ≤ b + 1 + fuel` by decide_tac >>
    qpat_x_assum `∀b. _` (qspec_then `b + 1` mp_tac) >>
    impl_tac >- asm_rewrite_tac [] >> strip_tac >>
    ONCE_REWRITE_TAC [sail2_valuesAuxiliaryTheory.while_rw] >>
    asm_simp_tac bool_ss [rsqrt_search_def, integerTheory.INT_ADD,
                          integerTheory.INT_MUL, integerTheory.INT_LT]) >>
  ONCE_REWRITE_TAC [sail2_valuesAuxiliaryTheory.while_rw] >>
  asm_simp_tac bool_ss [rsqrt_search_def, integerTheory.INT_ADD,
                        integerTheory.INT_MUL, integerTheory.INT_LT]
QED

Theorem estimate_bounds[local]:
  512 ≤ (b:num) ∧ b ≤ 1022 ⇒ 256 ≤ (b + 1) DIV 2 ∧ (b + 1) DIV 2 < 512
Proof
  simp[arithmeticTheory.X_LE_DIV, arithmeticTheory.DIV_LT_X] >>
  decide_tac
QED

Theorem recip_estimate_bounds[local]:
  256 ≤ a ∧ a < 512 ⇒ 256 ≤ recip_estimate a ∧ recip_estimate a < 512
Proof
  strip_tac >>
  simp[recip_estimate_def] >>
  irule estimate_bounds >>
  simp[arithmeticTheory.X_LE_DIV, arithmeticTheory.DIV_LE_X] >>
  decide_tac
QED

Theorem rsqrt_estimate_search[local]:
  128 ≤ a ∧ a < 512 ⇒
  sail2_values$while (512:int)
    (λx. &(if a < 256 then a * 2 + 1 else (a DIV 2 * 2 + 1) * 2) *
         (x + 1) * (x + 1) < &((2:num) ** 28)) (λx. x + 1) =
    &(rsqrt_search 512 (if a < 256 then a * 2 + 1 else (a DIV 2 * 2 + 1) * 2) 512) ∧
  256 ≤ rsqrt_estimate a ∧ rsqrt_estimate a < 512
Proof
  strip_tac >>
  `257 ≤ if a < 256 then a * 2 + 1 else (a DIV 2 * 2 + 1) * 2`
    by (COND_CASES_TAC >- decide_tac >>
        `128 ≤ a DIV 2` by simp[arithmeticTheory.X_LE_DIV] >>
        decide_tac) >>
  drule (Q.SPECL [`512`, `512`] rsqrt_while_search |> SIMP_RULE (srw_ss()) []) >>
  simp[rsqrt_estimate_def, LET_THM, estimate_bounds]
QED

Theorem fdiv_nat[local]:
  0 < d ⇒ fdiv_int (&n) (&d) = &(n DIV d)
Proof
  simp[armv9_p1Theory.fdiv_int_def, sail2_valuesTheory.tdiv_int_def, LET_THM,
       integerTheory.INT_ABS_NUM, integerTheory.INT_DIV] >>
  decide_tac
QED

val estimate_simps =
  [EVAL ``pow2 19``, EVAL ``pow2 28``, EVAL ``(2:num) ** 19``, EVAL ``(2:num) ** 28``,
   fdiv_nat, LET_THM, undefined_overrideTheory.undefined_bool0_def,
   undefined_overrideTheory.undefined_int0_def, sail2_concurrency_interfaceTheory.bind_def,
   bind_return_fail, sail2_state_monadTheory.assert_expS_def,
   integerTheory.INT_LT, integerTheory.INT_LE, integerTheory.INT_ADD,
   integerTheory.INT_MUL, pairTheory.ELIM_UNCURRY]

Theorem recip_estimate_asl[local]:
  256 ≤ a ∧ a < 512 ⇒ RecipEstimate (&a) F = returnS (&(recip_estimate a))
Proof
  strip_tac >>
  `0 < a * 2 + 1` by decide_tac >>
  drule_all recip_estimate_bounds >> simp[recip_estimate_def] >> strip_tac >>
  asm_simp_tac (srw_ss()) (armv9_p3Theory.RecipEstimate_def :: estimate_simps) >>
  asm_simp_tac bool_ss [Q.SPECL [`a:num`, `2`] arithmeticTheory.MULT_COMM, bind_return_fail]
QED

val estimate_ss = bool_ss ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss

val shift_one =
  map (SIMP_RULE estimate_ss [])
      [Q.INST [`n` |-> `1`] (SPEC_ALL simd_shr_int),
       Q.INST [`n` |-> `1`] simd_shl_int]

Theorem rsqrt_estimate_asl[local]:
  128 ≤ a ∧ a < 512 ⇒ RecipSqrtEstimate (&a) F = returnS (&(rsqrt_estimate a))
Proof
  strip_tac >>
  drule_all rsqrt_estimate_search >>
  simp_tac estimate_ss [rsqrt_estimate_def, LET_THM] >> strip_tac >>
  Cases_on `a < 256` >> FULL_SIMP_TAC estimate_ss [] >>
  asm_simp_tac estimate_ss
    (armv9_p3Theory.RecipSqrtEstimate_def :: shift_one @ estimate_simps @
     [integerTheory.INT_DIV])
QED

Theorem estimate_bound32[local]:
  w2n (w:word32) < 2 ** 32
Proof
  mp_tac (Q.ISPEC `w:word32` wordsTheory.w2n_lt) >> simp[wordsTheory.dimword_def]
QED

Theorem estimate_high_bits[local]:
  w2n (((31 >< 23) (w:word32)):word9) = w2n w DIV 2 ** 23
Proof
  assume_tac estimate_bound32 >>
  Cases_on `w` >>
  `n DIV 2 ** 23 < 512` by fs[arithmeticTheory.DIV_LT_X] >>
  fs[wordsTheory.word_extract_n2w, wordsTheory.w2n_n2w, bitTheory.BITS_THM,
       arithmeticTheory.LESS_MOD]
QED

Theorem rsqrt_top2[local]:
  (((31 >< 30) (w:word32)):word2) = 0w ⇔ w2n w < 2 ** 30
Proof
  assume_tac estimate_bound32 >>
  Cases_on `w` >>
  `n DIV 2 ** 30 < 4` by fs[arithmeticTheory.DIV_LT_X] >>
  ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >>
  fs[wordsTheory.word_extract_n2w, wordsTheory.w2n_n2w,
       bitTheory.BITS_THM, arithmeticTheory.LESS_MOD, arithmeticTheory.DIV_EQ_0]
QED

Theorem recip_top_bit[local]:
  word_bit 31 (w:word32) ⇔ 2147483648 ≤ w2n w
Proof
  Cases_on `w` >>
  fs[GSYM wordsTheory.word_msb |> INST_TYPE [alpha |-> ``:32``]
      |> SIMP_RULE (srw_ss()) [],
     wordsTheory.word_msb_n2w_numeric, wordsTheory.INT_MIN_def]
QED

Theorem recip_msb_slice[local]:
  ((vec_of_bits [access_vec_dec (w:word32) 31] : word1) = 0w) ⇔ ¬word_bit 31 w
Proof
  simp[SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:32``] vec_of_bits_msb),
       wordsTheory.word_msb] >>
  Cases_on `word_bit 31 w` >> simp[] >> EVAL_TAC
QED

Theorem estimate_concat[local]:
  (concat_vec (integer_subrange (&r) 8 0 : word9) (0w : 23 word) : word32) =
  n2w r << 23
Proof
  `(integer_subrange (&r) 8 0 : word9) = n2w r`
    by (mp_tac (INST_TYPE [alpha |-> ``:9``] (Q.INST [`z` |-> `&r:int`] integer_subrange_word)) >>
        simp[integer_wordTheory.i2w_pos]) >>
  `∀w:word32. (concat_vec (w2w w:word9) (0w:23 word):word32) = w << 23`
    by (gen_tac >> simp[sail2_operators_mwordsTheory.concat_vec_def,
                        wordsTheory.word_concat_def, wordsTheory.word_join_def] >>
        blastLib.BBLAST_TAC) >>
  pop_assum (qspec_then `n2w r` mp_tac) >>
  simp[wordsTheory.w2w_n2w]
QED

val estimate_word_simps =
  [LET_THM, undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.undefined_int0_def,
   undefined_overrideTheory.undefined_bitvector0_def, sail2_concurrency_interfaceTheory.bind_def,
   sail2_state_monadTheory.assert_expS_def, wordsTheory.word_len_def,
   wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
   sail2_operators_mwordsTheory.slice_def, sail2_operators_mwordsTheory.subrange_vec_dec_def,
   sail2_valuesTheory.nat_of_int_def,
   lemTheory.w2ui_def, bind_return_fail, vec_of_bits_msb, estimate_high_bits,
   armv9_p1Theory.Ones_def, armv9_p1Theory.sail_ones_def, armv9_p1Theory.Zeros_def,
   sail2_operators_mwordsTheory.not_vec_def, sail2_operators_mwordsTheory.zeros_def,
   estimate_concat, SIMP_RULE (srw_ss()) [] rsqrt_top2, pairTheory.ELIM_UNCURRY]

Theorem unsigned_recip_estimate_word:
  UnsignedRecipEstimate (w:word32) =
    returnS (if word_bit 31 w then n2w (recip_estimate (w2n w DIV 2 ** 23)) << 23
             else 0xffffffffw)
Proof
  `w2n w < 4294967296` by ACCEPT_TAC (SIMP_RULE (srw_ss()) [] estimate_bound32) >>
  `w2n w DIV 8388608 < 512` by simp[arithmeticTheory.DIV_LT_X] >>
  Cases_on `word_bit 31 w` >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    (armv9_p3Theory.UnsignedRecipEstimate_def :: recip_msb_slice :: estimate_word_simps)
  >- (
    `256 ≤ w2n w DIV 8388608` by fs[arithmeticTheory.X_LE_DIV, recip_top_bit] >>
    asm_simp_tac (srw_ss()) (recip_estimate_asl :: estimate_word_simps)) >>
  EVAL_TAC
QED

Theorem unsigned_rsqrt_estimate_word:
  UnsignedRSqrtEstimate (w:word32) =
    returnS (if w2n w < 2 ** 30 then 0xffffffffw
             else n2w (rsqrt_estimate (w2n w DIV 2 ** 23)) << 23)
Proof
  `w2n w < 4294967296` by ACCEPT_TAC (SIMP_RULE (srw_ss()) [] estimate_bound32) >>
  `w2n w DIV 8388608 < 512` by simp[arithmeticTheory.DIV_LT_X] >>
  Cases_on `w2n w < 1073741824` >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    (armv9_p3Theory.UnsignedRSqrtEstimate_def :: estimate_word_simps)
  >- EVAL_TAC >>
  `128 ≤ w2n w DIV 8388608` by (simp[arithmeticTheory.X_LE_DIV] >> decide_tac) >>
  asm_simp_tac (srw_ss()) (rsqrt_estimate_asl :: estimate_word_simps)
QED
