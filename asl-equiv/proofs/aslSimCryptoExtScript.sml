Theory aslSimCryptoExt
Ancestors aslSimCryptoLemmas aslMemLemmas armv9_p3 arm64Crypto arm64Isa arm64Asl aslLemmas
Libs aslSimCryptoLib wordsLib

open aslSimCryptoLib

Theorem sha512_insert_lo_hi[local]:
  word_modify (λi. COND (i ≤ 63) ((l:word64) ' i))
    (word_modify (λi. COND (64 ≤ i ∧ i ≤ 127) ((h:word64) ' (i - 64))) (x:word128)) = lanes64 l h
Proof
  srw_tac [fcpLib.FCP_ss, numSimps.ARITH_ss]
    [wordsTheory.word_modify_def, wordsTheory.w2w, lanes64_def,
     wordsTheory.word_lsl_def, wordsTheory.word_or_def] >>
  Cases_on `i < 64` >> simp[]
QED

Theorem sha512_shift6[local]:
  (0w : 6 word) @@ ((127 >< 70) (d:word128) : 58 word) = lane64 1 d >>> 6 ∧
  (0w : 6 word) @@ ((63 >< 6) d : 58 word) = lane64 0 d >>> 6
Proof
  simp[lane64_def] >> blastLib.BBLAST_TAC
QED

Theorem sha512_read_lanes[local]:
  lane64 0 (lanes64 lo hi) = lo ∧ lane64 1 (lanes64 lo hi) = hi
Proof
  simp[lane64_def, lanes64_def] >> blastLib.BBLAST_TAC
QED

Theorem sha512_overwrite_lo[local]:
  word_modify (λi. COND (i ≤ 63) ((l:word64) ' i))
    (word_modify (λi. COND (i ≤ 63) ((p:word64) ' i)) (x:word128)) =
  word_modify (λi. COND (i ≤ 63) (l ' i)) x
Proof
  srw_tac [fcpLib.FCP_ss] [wordsTheory.word_modify_def] >>
  Cases_on `i ≤ 63` >> simp[]
QED

val ext_simps =
  [crypto_three_value_def, crypto_two_value_def, sm3_partw1_def, sm3_partw2_def,
   sm3_p1_def, rol32_def, rol64_def, sha512_hash_def, sha512_hash2_def,
   sha512_schedule0_def, sha512_schedule1_def, sha512_sum0_def, sha512_sum1_def,
   sha512_sigma0_def, sha512_sigma1_def, crypto_shift7_lane64,
   sha512_insert_lo_hi, sha512_shift6, sha512_read_lanes, sha512_overwrite_lo,
   crypto_insert_lanes32, crypto_insert_lanes64, crypto_lane_extract,
   crypto_read_lanes32, crypto_lane32_xor, crypto_concat_lanes32,
   wordsTheory.WORD_AND_COMM, bitstringTheory.word_ror_alt,
   AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
   AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM, LET_THM]

Theorem asl_sim_rax1:
  asl_sim_both (CryptoThree F 3w d n m)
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
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC (lanes64_def :: lane64_def :: ext_simps) >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_sha512su0:
  asl_sim_both (CryptoTwo 0w d n)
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
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_shift7_lane64, crypto_insert_lanes64, crypto_lane_extract,
    crypto_two_value_def, sha512_schedule0_def, sha512_sigma0_def,
    bitstringTheory.word_ror_alt, wordsTheory.WORD_ADD_COMM,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM]
QED

Theorem asl_sim_sha512su1:
  asl_sim_both (CryptoThree F 2w d n m)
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
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_extract_insert, crypto_extract_disjoint,
    crypto_extract_disjoint_low, vreg_read_write_low, wordsTheory.WORD_EXTRACT_COMP_THM] >>
  CRYPTO_VALUE_TAC ext_simps
QED

Theorem asl_sim_sha512h:
  asl_sim_both (CryptoThree F 0w d n m)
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
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_extract_insert, crypto_extract_disjoint,
    crypto_extract_disjoint_low, vreg_read_write_low, wordsTheory.WORD_EXTRACT_COMP_THM] >>
  CRYPTO_VALUE_TAC ext_simps
QED

Theorem asl_sim_sha512h2:
  asl_sim_both (CryptoThree F 1w d n m)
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
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_extract_insert, crypto_extract_disjoint,
    crypto_extract_disjoint_low, vreg_read_write_low, wordsTheory.WORD_EXTRACT_COMP_THM] >>
  CRYPTO_VALUE_TAC ext_simps
QED

val _ = aslEvalLib.rounds_per_step := 1

val READ_STEP_TAC = crypto_read_step []

val WRITE_STEP_TAC = Lib.with_flag (aslEvalLib.rounds_per_step, 4) STEP_TAC

Theorem sm3_read_low96[local]:
  lane32 0 (word_modify (λi. COND (i ≤ 95) ((a:96 word) ' i)) (x:word128)) = (31 >< 0) a ∧
  lane32 1 (word_modify (λi. COND (i ≤ 95) (a ' i)) x) = (63 >< 32) a ∧
  lane32 2 (word_modify (λi. COND (i ≤ 95) (a ' i)) x) = (95 >< 64) a
Proof
  simp[lane32_def] >> blastLib.BBLAST_TAC
QED

Theorem sm3_extract_xor96[local]:
  ((31 >< 0) ((((95 >< 0) (x:word128)) : 96 word) ??
     ((((c:word32) @@ (b:word32)) : word64) @@ (a:word32))) : word32) = lane32 0 x ?? a ∧
  ((63 >< 32) ((((95 >< 0) x) : 96 word) ??
     (((c @@ b) : word64) @@ a)) : word32) = lane32 1 x ?? b ∧
  ((95 >< 64) ((((95 >< 0) x) : 96 word) ??
     (((c @@ b) : word64) @@ a)) : word32) = lane32 2 x ?? c
Proof
  simp[lane32_def] >> blastLib.BBLAST_TAC
QED

Theorem sm3_overwrite_high[local]:
  word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) ((a:word32) ' (i - 96)))
    (word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) ((b:word32) ' (i - 96))) (x:word128)) =
  word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) (a ' (i - 96))) x
Proof
  srw_tac [fcpLib.FCP_ss] [wordsTheory.word_modify_def] >>
  Cases_on `96 ≤ i ∧ i ≤ 127` >> simp[]
QED

Theorem sm3_write128[local]:
  word_modify (λi. COND (i ≤ 127) ((v:word128) ' i)) (x:word128) = v ∧
  ((127 >< 0) v : word128) = v
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] [wordsTheory.word_modify_def]
QED

Theorem sm3_replace_high_lane[local]:
  word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) ((x:word32) ' (i - 96)))
    (v:word128) = lanes32 (lane32 0 v) (lane32 1 v) (lane32 2 v) x
Proof
  simp[lanes32_def, lane32_def] >> blastLib.BBLAST_TAC
QED

val NORMALIZE_SM3_LANES_TAC =
  memo_crypto_rewrite
    [arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0, AND_CLAUSES,
     sm3_read_low96, sm3_extract_xor96, sm3_overwrite_high, sm3_replace_high_lane, crypto_lane_extract,
     crypto_insert_lanes32]

val sm3_schedule_simps =
  [crypto_three_value_def, sm3_partw1_def, sm3_partw2_def, sm3_p1_def, rol32_def,
   crypto_lane_extract, crypto_lane32_xor, crypto_concat_lanes32, crypto_read_lanes32,
   crypto_insert_lanes32, LET_THM, AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM]

Theorem asl_sim_sm3partw1:
  asl_sim_both (CryptoThree T 0w d n m)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [crypto_extract_insert, crypto_extract_disjoint,
    crypto_extract_disjoint_low, vreg_read_write_low, wordsTheory.WORD_EXTRACT_COMP_THM] >>
  NORMALIZE_SM3_LANES_TAC >>
  CRYPTO_VALUE_TAC sm3_schedule_simps
QED

Theorem asl_sim_sm3partw2:
  asl_sim_both (CryptoThree T 1w d n m)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [crypto_extract_insert, crypto_extract_disjoint,
    crypto_extract_disjoint_low, vreg_read_write_low, wordsTheory.WORD_EXTRACT_COMP_THM] >>
  NORMALIZE_SM3_LANES_TAC >>
  memo_crypto_rewrite [sm3_write128, sm3_replace_high_lane] >>
  CRYPTO_VALUE_TAC sm3_schedule_simps
QED

Theorem sm4_table_extract[local]:
  k < 256 ⇒
  (((8 * k + 7) >< (8 * k)) (n2w p : 2048 word) : word8) = n2w (p DIV 256 ** k)
Proof
  strip_tac >>
  `MIN (8 * k + 7) 2047 = 8 * k + 7` by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  `SUC (8 * k + 7) - 8 * k = 8` by decide_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.word_extract_n2w, bitTheory.BITS_THM,
     arithmeticTheory.EXP_EXP_MULT, wordsTheory.n2w_11, arithmeticTheory.MOD_MOD]
QED

Theorem sm4_sbox_asl[local]:
  armv9_p3$Sbox (b:word8) = sm4_sbox b
Proof
  `w2n b < 256` by
    (mp_tac (Q.ISPEC `b:word8` wordsTheory.w2n_lt) >>
     simp_tac (bool_ss ++ wordsLib.SIZES_ss) []) >>
  `w2n b ≤ 255` by decide_tac >>
  `(255:int) - &(w2n b) = &(255 - w2n b)` by metis_tac[integerTheory.INT_SUB] >>
  `∀l. (&l + 8 - 1 : int) = &(l + 7)` by
    (gen_tac >> PURE_REWRITE_TAC [GSYM integerTheory.INT_ADD] >>
     intLib.ARITH_TAC) >>
  `∀k. (&k * 8 : int) = &(8 * k)` by
    (gen_tac >> PURE_REWRITE_TAC [GSYM integerTheory.INT_MUL] >> intLib.ARITH_TAC) >>
  `∀k. sail2_values$nat_of_int (&k) = k` by
    simp[sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM] >>
  `255 - w2n b < 256` by decide_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [armv9_p3Theory.Sbox_def, sm4_sbox_def, sm4_sbox_table_def, LET_THM,
     lemTheory.w2ui_def, sail2_operators_mwordsTheory.slice_def,
     sail2_operators_mwordsTheory.subrange_vec_dec_def, sm4_table_extract]
QED

Theorem crypto_insert_lanes8[local]:
  word_modify (λi. COND (24 ≤ i ∧ i ≤ 31) ((d:word8) ' (i - 24)))
    (word_modify (λi. COND (16 ≤ i ∧ i ≤ 23) ((c:word8) ' (i - 16)))
      (word_modify (λi. COND (8 ≤ i ∧ i ≤ 15) ((b:word8) ' (i - 8)))
        (word_modify (λi. COND (i ≤ 7) ((a:word8) ' i)) (x:word32)))) =
  w2w a || w2w b << 8 || w2w c << 16 || w2w d << 24
Proof
  simp[fcpTheory.CART_EQ] >> rpt strip_tac >>
  simp[wordsTheory.word_modify_def, fcpTheory.FCP_BETA, wordsTheory.word_or_def,
       wordsTheory.word_lsl_def, wordsTheory.w2w] >>
  Cases_on `i < 8` >- simp[] >>
  Cases_on `i < 16` >- simp[] >>
  Cases_on `i < 24` >> simp[]
QED

Theorem sm4_byte_extracts[local]:
  ((31 >< 24) (x:word32) : word8) = w2w (x >>> 24) ∧
  ((23 >< 16) x : word8) = w2w (x >>> 16) ∧
  ((15 >< 8) x : word8) = w2w (x >>> 8) ∧
  ((7 >< 0) x : word8) = w2w x
Proof
  blastLib.BBLAST_TAC
QED

Theorem sm4_read_unwritten_lanes[local]:
  let put0 = λ(a:word32) (v:word128). word_modify (λi. COND (i ≤ 31) (a ' i)) v;
      put1 = λ(a:word32) (v:word128). word_modify (λi. COND (32 ≤ i ∧ i ≤ 63) (a ' (i - 32))) v
  in
    lane32 2 (put0 a v) = lane32 2 v ∧ lane32 3 (put0 a v) = lane32 3 v ∧
    lane32 3 (put1 a v) = lane32 3 v
Proof
  simp[LET_THM, lane32_def] >> blastLib.BBLAST_TAC
QED

Theorem sm4_read_unwritten_bytes[local]:
  let put0 = λ(a:word8) (v:word32). word_modify (λi. COND (i ≤ 7) (a ' i)) v;
      put1 = λ(a:word8) (v:word32). word_modify (λi. COND (8 ≤ i ∧ i ≤ 15) (a ' (i - 8))) v;
      put2 = λ(a:word8) (v:word32). word_modify (λi. COND (16 ≤ i ∧ i ≤ 23) (a ' (i - 16))) v
  in
    ((15 >< 8) (put0 a v) : word8) = (15 >< 8) v ∧
    ((23 >< 16) (put0 a v) : word8) = (23 >< 16) v ∧
    ((31 >< 24) (put0 a v) : word8) = (31 >< 24) v ∧
    ((23 >< 16) (put1 a v) : word8) = (23 >< 16) v ∧
    ((31 >< 24) (put1 a v) : word8) = (31 >< 24) v ∧
    ((31 >< 24) (put2 a v) : word8) = (31 >< 24) v
Proof
  simp[LET_THM] >> blastLib.BBLAST_TAC
QED

Theorem sm4_sub_extracts[local]:
  w2w (sm4_sbox ((7 >< 0) x)) || (w2w (sm4_sbox ((15 >< 8) x)) << 8) ||
  (w2w (sm4_sbox ((23 >< 16) x)) << 16) || (w2w (sm4_sbox ((31 >< 24) x)) << 24) =
  sm4_sub x
Proof
  simp[sm4_sub_def, sm4_byte_extracts]
QED

Theorem sm4_vreg_index[local]:
  (if (32:int) - 1 - &w2n (r:word5) < 0 then 0
   else Num (ABS (32 - 1 - &w2n r))) = 31 - w2n r
Proof
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss)
    [aslLemmasTheory.Num_ABS_31_w2n, vreg_index_nonneg]
QED

val _ = use_crypto_equations [sm4_sbox_asl]
val READ_SM4_STEP_TAC = crypto_read_step [sm4_sbox_asl]

val foreachM = ``sail2_monadic_combinators$foreachM``

val sm4_lane_rules =
  [arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0, AND_CLAUSES, combinTheory.I_THM,
   crypto_insert_lanes32, crypto_insert_lanes8, crypto_lane_extract, crypto_read_lanes32,
   SIMP_RULE bool_ss [LET_THM] sm4_read_unwritten_lanes,
   SIMP_RULE bool_ss [LET_THM] sm4_read_unwritten_bytes, sm4_sub_extracts, sm4_vreg_index]

val NORMALIZE_SM4_LANES_TAC = memo_crypto_rewrite sm4_lane_rules

fun HIDE_SM4_ROUND_TAC (goal as (asms, g)) =
  let
    val vars = free_varsl (g :: asms)
    fun round_input t =
      case strip_comb t of
        (f, [_, state, _]) =>
          if same_const f foreachM andalso List.all (fn v => tmem v vars) (free_vars state) then
            (case pairSyntax.strip_pair state of [_, _, x] => SOME x | _ => NONE)
          else NONE
      | _ => NONE
    val input = Option.mapPartial round_input (total (find_term (isSome o round_input)) g)
  in
    case input of
      SOME x =>
        if is_var x then ALL_TAC goal else
          let val name = variant vars (mk_var ("sm4_lanes", type_of x))
          in markerLib.ABBREV_TAC (mk_eq (name, x)) goal end
    | NONE => ALL_TAC goal
  end

fun SM4_READ_STEP_TAC goal =
  if can vreg_result goal then ALL_TAC goal else
  let
    val remaining = ref 1
    fun stop c =
      same_const c foreachM andalso
      (if !remaining = 0 then true else (remaining := !remaining - 1; false))
  in
    (Lib.with_flag (computeLib.stoppers, SOME stop) READ_SM4_STEP_TAC >>
     NORMALIZE_SM4_LANES_TAC >> HIDE_SM4_ROUND_TAC) goal
  end

fun EXPAND_SM4_TAC (goal as (asms, _)) =
  let
    val abbreviations = List.filter (can (match_term ``Abbrev p``)) asms
    val equations = map (PURE_REWRITE_RULE [markerTheory.Abbrev_def] o ASSUME) abbreviations
  in
    memo_crypto_rewrite (equations @ crypto_vreg_rewrites asms @ sm4_lane_rules) goal
  end

fun memo_sm4_simp ths =
  Conv.memoize SOME (Redblackmap.mkDict Term.compare) (K true) UNCHANGED
    (SIMP_CONV (bool_ss ++ wordsLib.SIZES_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss) ths)

val SM4_ROUNDS_TAC =
  CONV_TAC (RHS_CONV (memo_sm4_simp [get_vec, crypto_two_value_def, crypto_three_value_def,
    numLib.SUC_RULE sm4_rounds_def, LET_THM, crypto_read_lanes32, crypto_lane32_shift]))

Theorem sm4_rotates[local]:
  rol32 x 2 = x #>> 30 ∧ rol32 x 10 = x #>> 22 ∧
  rol32 x 18 = x #>> 14 ∧ rol32 x 24 = x #>> 8 ∧
  rol32 x 13 = x #>> 19 ∧ rol32 x 23 = x #>> 9
Proof
  simp[rol32_def]
QED

Theorem sm4_write_bits[local]:
  (2047 -- 0) (v:word128) = v
Proof
  irule wordsTheory.WORD_ALL_BITS >> EVAL_TAC
QED

Theorem sm4_narrow[local]:
  (w2w (w2w (v:word128):2048 word) : word128) = v
Proof
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.w2w_w2w, sm4_write_bits, wordsTheory.w2w_id]
QED

val FINISH_SM4_TAC =
  memo_crypto_rewrite [sm4_rotates, sm4_narrow, sm4_write_bits, crypto_write128,
                       wordsTheory.WORD_XOR_ASSOC, wordsTheory.w2w_id] >>
  TRY REFL_TAC

Theorem asl_sim_sm4e[local]:
  asl_sim_both (CryptoTwo 1w d n)
Proof
  START_CRYPTO_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  EXPAND_SM4_TAC >>
  SM4_ROUNDS_TAC >>
  FINISH_SM4_TAC
QED

Theorem asl_sim_sm4ekey[local]:
  asl_sim_both (CryptoThree T 2w d n m)
Proof
  START_CRYPTO_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >> SM4_READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  EXPAND_SM4_TAC >>
  SM4_ROUNDS_TAC >>
  FINISH_SM4_TAC
QED

Theorem asl_sim_crypto_three:
  asl_sim_both (CryptoThree sm opc d n m)
Proof
  Cases_on `sm` >> wordsLib.Cases_on_word_value `opc` >>
  simp[asl_sim_rax1, asl_sim_sha512h, asl_sim_sha512h2, asl_sim_sha512su1,
       asl_sim_sm3partw1, asl_sim_sm3partw2, asl_sim_sm4ekey, asl_sim_both_def,
       asl_sim_def, asl_sim_full_def, encode_def]
QED

Theorem asl_sim_crypto_two:
  asl_sim_both (CryptoTwo opc d n)
Proof
  wordsLib.Cases_on_word_value `opc` >>
  simp[asl_sim_sha512su0, asl_sim_sm4e, asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
