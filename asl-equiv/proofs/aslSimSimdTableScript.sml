Theory aslSimSimdTable
Ancestors aslLemmas aslSimCryptoLemmas aslSimSimdLanes arm64Simd arm64Isa arm64Asl integer_word
Libs aslSimCryptoLib aslMemLib wordsLib

val table_byte_bound =
  intLib.ARITH_PROVE ``(k:int) < n ∧ n * 8 ≤ size ⇒ (k + 1) * 8 ≤ size``

Theorem table_byte_step[local]:
  n * 8 ≤ &dimindex(:β) ∧ 0 ≤ i ∧ (i + 1) * 8 ≤ &dimindex(:α) ⇒
  (if w2ui (index:word8) < n then
     bind (Elem_read (table:β word) (w2ui index) 8)
       (λb:word8. Elem_set (dst:α word) i 8 b)
   else returnS dst) =
  returnS
    (if w2ui index < n then
       update_subrange_vec_dec dst ((i + 1) * 8 - 1) (i * 8)
         (subrange_vec_dec table (w2ui index * 8 + 8 - 1) (w2ui index * 8) : word8)
     else dst)
Proof
  strip_tac >>
  Cases_on `w2ui index < n` >>
  asm_rewrite_tac [] >>
  `(w2ui index + 1) * 8 ≤ &dimindex(:β)` by metis_tac [table_byte_bound] >>
  `0 ≤ w2ui index` by simp[lemTheory.w2ui_def, integerTheory.INT_POS] >>
  asm_simp_tac bool_ss
    [armv9_p1Theory.Elem_read_def, armv9_p1Theory.Elem_set_def,
       wordsTheory.word_len_def, integerTheory.INT_GE, LET_THM,
       sail2_state_monadTheory.assert_expS_def, sail2_concurrency_interfaceTheory.bind_def,
       bind_return_fail]
QED

Theorem foreach_pure[local]:
  ∀xs initial action combine.
    (∀i acc. MEM i xs ⇒ action i acc = returnS (combine acc i)) ⇒
    foreachM xs initial action = returnS (FOLDL combine initial xs)
Proof
  Induct >>
  ONCE_REWRITE_TAC [foreachM_rw] >>
  simp[sail2_concurrency_interfaceTheory.bind_def] >>
  rpt strip_tac >>
  `action h initial = returnS (combine initial h)` by simp[] >>
  asm_rewrite_tac [bind_return_fail] >>
  BETA_TAC >>
  first_x_assum irule >>
  metis_tac []
QED

Theorem table_read_index[local]:
  0 ≤ i ∧ (i + 1) * 8 ≤ &dimindex(:α) ⇒
  Elem_read (indices:α word) i 8 =
  returnS (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8)
Proof
  strip_tac >>
  asm_simp_tac bool_ss
    [armv9_p1Theory.Elem_read_def, wordsTheory.word_len_def, integerTheory.INT_GE,
     sail2_state_monadTheory.assert_expS_def, sail2_concurrency_interfaceTheory.bind_def,
     bind_return_fail]
QED

Theorem table_lane[local]:
  size * 8 ≤ &dimindex(:β) ∧ 0 ≤ i ∧ (i + 1) * 8 ≤ &dimindex(:α) ⇒
  bind (Elem_read (indices:α word) i 8)
    (λb:word8.
      bind (if w2ui b < size then bind (Elem_read (table:β word) (w2ui b) 8)
              (λx:word8. Elem_set (dst:α word) i 8 x)
            else returnS dst)
        (λv. returnS (w2ui b,v))) =
  returnS
    (w2ui (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8),
     if w2ui (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8) < size then
       update_subrange_vec_dec dst ((i + 1) * 8 - 1) (i * 8)
         (subrange_vec_dec table
           (w2ui (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8) * 8 + 8 - 1)
           (w2ui (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8) * 8) : word8)
     else dst)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [table_read_index, table_byte_step] >>
  simp[sail2_concurrency_interfaceTheory.bind_def, bind_return_fail]
QED

Definition table_result_def[local]:
  table_result size xs (initial,dst:α word) (indices:α word) (table:β word) =
    FOLDL (λ(index,result) i.
      let ix = w2ui (subrange_vec_dec indices (i * 8 + 8 - 1) (i * 8) : word8) in
      (ix, if ix < size then
         update_subrange_vec_dec result ((i + 1) * 8 - 1) (i * 8)
           (subrange_vec_dec table (ix * 8 + 8 - 1) (ix * 8) : word8)
       else result)) (initial,dst) xs
End

Theorem table_loop[local]:
  size * 8 ≤ &dimindex(:β) ∧
  EVERY (λi. 0 ≤ i ∧ (i + 1) * 8 ≤ &dimindex(:α)) xs ⇒
  foreachM xs (initial,dst:α word)
    (λi (index,result).
      bind (Elem_read (indices:α word) i 8)
        (λb:word8.
          bind (if w2ui b < size then bind (Elem_read (table:β word) (w2ui b) 8)
                  (λx:word8. Elem_set result i 8 x)
                else returnS result)
            (λv. returnS (w2ui b,v)))) =
  returnS (table_result size xs (initial,dst) indices table)
Proof
  simp[listTheory.EVERY_MEM, table_result_def, LET_THM] >>
  strip_tac >>
  irule foreach_pure >>
  gen_tac >>
  Cases >>
  simp[table_lane]
QED

Theorem table_insert_bit[local]:
  b < dimindex(:α) ⇒
  (bit_field_insert (8 * k + 7) (8 * k) (v:word8) (dst:α word)) ' b =
  (if b DIV 8 = k then v ' (b MOD 8) else dst ' b)
Proof
  strip_tac >>
  `b = b DIV 8 * 8 + b MOD 8 ∧ b MOD 8 < 8` by simp[arithmeticTheory.DIVISION] >>
  `(8 * k ≤ b ∧ b ≤ 8 * k + 7) ⇔ b DIV 8 = k` by decide_tac >>
  Cases_on `b DIV 8 = k` >>
  fs[wordsTheory.bit_field_insert_def, wordsTheory.WORD_MODIFY_BIT] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem table_fold_bit[local]:
  b < dimindex(:α) ⇒
  (FOLDL (λdst k. if valid k then bit_field_insert (8 * k + 7) (8 * k) (byte k:word8) dst
                   else dst) (old:α word) (GENLIST I nlanes)) ' b =
  (if b DIV 8 < nlanes ∧ valid (b DIV 8) then byte (b DIV 8) ' (b MOD 8) else old ' b)
Proof
  Induct_on `nlanes` >>
  simp[listTheory.GENLIST, listTheory.FOLDL_SNOC] >>
  rpt strip_tac >>
  Cases_on `valid nlanes` >> Cases_on `b DIV 8 = nlanes` >>
  fs[table_insert_bit, DECIDE ``(a:num) < SUC b ⇔ a < b ∨ a = b``]
QED

Theorem table_fold_snd[local]:
  ∀xs index old select valid byte.
    SND (FOLDL (λ(i,dst) k.
      (select k, if valid k then bit_field_insert (8 * k + 7) (8 * k)
                                      (byte k:word8) dst else dst)) (index,old:α word) xs) =
    FOLDL (λdst k. if valid k then bit_field_insert (8 * k + 7) (8 * k) (byte k) dst
                   else dst) old xs
Proof
  Induct >>
  simp[] >>
  rpt gen_tac >>
  first_x_assum (qspecl_then [`select h`, `if valid h then
    bit_field_insert (8 * h + 7) (8 * h) (byte h:word8) old else old`,
    `select`, `valid`, `byte`] ACCEPT_TAC)
QED

Theorem table_put_bit[local]:
  b < 128 ⇒ ((put_lane 8 k v) ' b ⇔ b DIV 8 = k ∧ v ' (b MOD 8))
Proof
  strip_tac >>
  `b = b DIV 8 * 8 + b MOD 8 ∧ b MOD 8 < 8` by simp[arithmeticTheory.DIVISION] >>
  `(8 * k ≤ b ∧ b - 8 * k < 8) ⇔ b DIV 8 = k` by decide_tac >>
  `b - 8 * k < 128` by decide_tac >>
  Cases_on `8 * k ≤ b` >> Cases_on `b - 8 * k < 8` >>
  full_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [put_lane_def, wordsTheory.word_lsl_def, wordsTheory.word_and_def, wordsTheory.w2w,
     simd_mask_bit] >>
  `b - 8 * k = b MOD 8` by decide_tac >> simp[]
QED

Theorem table_lanes_bit[local]:
  b < 128 ⇒
  ((simd_table_lanes regs nlanes t0 t1 t2 t3 indices old) ' b ⇔
   b DIV 8 < nlanes ∧
   (simd_table_byte regs (w2n (elem 8 (b DIV 8) indices)) t0 t1 t2 t3
      (elem 8 (b DIV 8) old)) ' (b MOD 8))
Proof
  Induct_on `nlanes` >>
  simp[simd_table_lanes_def, wordsTheory.word_or_def, wordsTheory.word_0, table_put_bit] >>
  rpt strip_tac >>
  Cases_on `b DIV 8 = nlanes` >>
  full_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
    [table_put_bit, DECIDE ``a:num < SUC b ⇔ a < b ∨ a = b``]
QED

Theorem table_index[local]:
  (&k * 8 + 8 - 1:int) = &(8 * k + 7) ∧
  ((&k + 1) * 8 - 1:int) = &(8 * k + 7) ∧
  (&k * 8:int) = &(8 * k) ∧
  (&k * 128 + 127:int) = &(128 * k + 127) ∧
  (&k * 128:int) = &(128 * k)
Proof
  REWRITE_TAC [GSYM integerTheory.INT_ADD, GSYM integerTheory.INT_MUL] >>
  intLib.ARITH_TAC
QED

Theorem table_range[local]:
  subrange_vec_dec v (&k * 8 + 8 - 1) (&k * 8) = ((8 * k + 7) >< (8 * k)) v
Proof
  PURE_REWRITE_TAC [table_index] >>
  simp[sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
       integerTheory.INT_GE]
QED

Theorem table_range_num[local]:
  subrange_vec_dec v (&(8 * k) + 8 - 1) (&(8 * k)) = ((8 * k + 7) >< (8 * k)) v
Proof
  `(&(8 * k):int) = &k * 8` by (PURE_REWRITE_TAC [GSYM integerTheory.INT_MUL] >> intLib.ARITH_TAC) >>
  asm_rewrite_tac [table_range]
QED

Theorem table_fold_map_int[local]:
  FOLDL (λ(i,dst) k. f i dst k) acc (MAP int_of_num xs) =
  FOLDL (λ(i,dst) k. f i dst (&k)) acc xs
Proof
  simp[rich_listTheory.FOLDL_MAP, combinTheory.o_DEF] >>
  AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem table_result_bits[local]:
  b < dimindex(:α) ⇒
  ((SND (table_result (&size) (MAP int_of_num (GENLIST I nlanes)) (initial,old:α word)
       indices table)) ' b ⇔
   if b DIV 8 < nlanes ∧ w2n (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) indices : word8) < size then
     (((8 * w2n (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) indices : word8) + 7) ><
       (8 * w2n (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) indices : word8))) table : word8) ' (b MOD 8)
   else old ' b)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [table_result_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV (HO_REWR_CONV table_fold_map_int)) >>
  PURE_REWRITE_TAC [table_range, lemTheory.w2ui_def, table_index,
    sail2_operators_mwordsTheory.update_subrange_vec_dec_def] >>
  simp_tac (srw_ss()) [sail2_valuesTheory.nat_of_int_def, integerTheory.INT_GE] >>
  CONV_TAC (DEPTH_CONV (HO_REWR_CONV table_fold_snd)) >>
  simp[table_fold_bit, table_range_num]
QED

Theorem table_w2w_bit[local]:
  b < dimindex(:β) ⇒ (((w2w (v:α word):β word) ' b) ⇔ b < dimindex(:α) ∧ v ' b)
Proof
  simp[wordsTheory.w2w, fcpTheory.FCP_BETA]
QED

Theorem table_extract_bit[local]:
  8 * k + 8 ≤ dimindex(:β) ∧ c < 8 ⇒
  ((((8 * k + 7) >< (8 * k)) (v:β word) : word8) ' c ⇔ v ' (8 * k + c))
Proof
  strip_tac >>
  `c < dimindex(:β) ∧ c + 8 * k < dimindex(:β)` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def, table_w2w_bit] >>
  metis_tac [arithmeticTheory.ADD_COMM]
QED

val table_elem = INST_TYPE [alpha |-> ``:8``, beta |-> ``:128``] simd_elem_extract
  |> SIMP_RULE (srw_ss() ++ wordsLib.SIZES_ss) []

Theorem table_elem_low[local]:
  8 * k + 8 ≤ dimindex(:α) ∧ dimindex(:α) ≤ 128 ⇒
  (w2w (((8 * k + 7) >< (8 * k)) (w2w (v:word128):α word):word8):word64) = elem 8 k v
Proof
  strip_tac >>
  `8 * k + 8 ≤ 128` by decide_tac >>
  asm_simp_tac (srw_ss()) [GSYM table_elem] >>
  `(8 * k + 8 - 1) = 8 * k + 7` by decide_tac >>
  asm_rewrite_tac [] >>
  AP_TERM_TAC >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  rename1 `c < 8` >>
  `8 * k + c < dimindex(:α) ∧ 8 * k + c < 128` by decide_tac >>
  asm_simp_tac (srw_ss()) [table_extract_bit, table_w2w_bit]
QED

Theorem table_pack_insert[local]:
  b < dimindex(:β) ⇒
  ((update_subrange_vec_dec (dst:β word) (&k * 128 + 127) (&k * 128) (reg:word128)) ' b ⇔
   if 128 * k ≤ b ∧ b < 128 * k + 128 then reg ' (b - 128 * k) else dst ' b)
Proof
  PURE_REWRITE_TAC [table_index] >>
  simp[sail2_operators_mwordsTheory.update_subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
       integerTheory.INT_GE,
       wordsTheory.bit_field_insert_def, wordsTheory.WORD_MODIFY_BIT] >>
  rw[] >> fs[] >> decide_tac
QED

Theorem table_pack_byte_bit[local]:
  j < dimindex(:β) DIV 8 ∧ c < 8 ⇒
  ((update_subrange_vec_dec (dst:β word) (&k * 128 + 127) (&k * 128) (reg:word128) ' (c + 8 * j)) ⇔
   if 16 * k ≤ j ∧ j < 16 * k + 16 then reg ' (8 * (j - 16 * k) + c) else dst ' (c + 8 * j))
Proof
  strip_tac >>
  `dimindex(:β) = dimindex(:β) DIV 8 * 8 + dimindex(:β) MOD 8`
    by simp[arithmeticTheory.DIVISION] >>
  `c + 8 * j < dimindex(:β)` by decide_tac >>
  `(128 * k ≤ c + 8 * j ∧ c + 8 * j < 128 * k + 128) ⇔
   (16 * k ≤ j ∧ j < 16 * k + 16)` by decide_tac >>
  asm_simp_tac bool_ss [table_pack_insert] >>
  Cases_on `16 * k ≤ j ∧ j < 16 * k + 16` >> asm_rewrite_tac [] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem table_byte_bit[local]:
  j < 16 ∧ c < 8 ⇒ ((elem 8 j (v:word128)) ' c ⇔ v ' (8 * j + c))
Proof
  strip_tac >>
  `8 * j + 8 ≤ 128 ∧ 8 * j + 8 - 1 = 8 * j + 7 ∧ c < 64` by decide_tac >>
  asm_simp_tac (srw_ss()) [GSYM table_elem, table_w2w_bit, table_extract_bit]
QED

Theorem table_byte_lookup[local]:
  0 < regs ∧ regs ≤ 4 ∧ index < regs * 16 ⇒
  simd_table_byte regs index t0 t1 t2 t3 old = simd_table_byte regs index t0 t1 t2 t3 0w
Proof
  rpt strip_tac >>
  simp[simd_table_byte_def] >> rpt IF_CASES_TAC >> fs[] >> decide_tac
QED

Theorem table_byte_miss[local]:
  0 < regs ∧ regs * 16 ≤ index ⇒ simd_table_byte regs index t0 t1 t2 t3 old = old
Proof
  rw[simd_table_byte_def] >> decide_tac
QED

Theorem table_result_value[local]:
  dimindex(:α) = 8 * nlanes ∧ dimindex(:α) ≤ 128 ∧
  0 < regs ∧ regs ≤ 4 ∧ regs * 128 ≤ dimindex(:β) ∧
  indices = (w2w (full_indices:word128):α word) ∧ old = w2w (full_old:word128) ∧
  (∀j c. j < regs * 16 ∧ c < 8 ⇒
         ((table:β word) ' (8 * j + c) ⇔ (simd_table_byte regs j t0 t1 t2 t3 0w) ' c)) ⇒
  (w2w (SND (table_result (&(regs * 16)) (MAP int_of_num (GENLIST I nlanes))
    (initial,old:α word) indices table)):word128) =
  simd_table_lanes regs nlanes t0 t1 t2 t3 full_indices full_old
Proof
  rpt strip_tac >>
  simp_tac (srw_ss()) [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >> rename1 `b < 128` >>
  `b = b DIV 8 * 8 + b MOD 8 ∧ b MOD 8 < 8` by simp[arithmeticTheory.DIVISION] >>
  `(b < dimindex(:α)) ⇔ b DIV 8 < nlanes` by decide_tac >>
  asm_simp_tac (srw_ss()) [table_w2w_bit, table_lanes_bit] >>
  Cases_on `b DIV 8 < nlanes` >> fs[table_w2w_bit, table_lanes_bit] >>
  `8 * (b DIV 8) + 8 ≤ dimindex(:α)` by decide_tac >>
  `b < dimindex(:α)` by fs[] >>
  `(w2w (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) (indices:α word):word8):word64) =
   elem 8 (b DIV 8) full_indices` by
    (qpat_x_assum `indices = _` SUBST1_TAC >> irule table_elem_low >> simp[]) >>
  `w2n (elem 8 (b DIV 8) full_indices) =
   w2n (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) (indices:α word):word8)` by
    (qpat_x_assum `w2w _ = elem _ _ _`
      (ACCEPT_TAC o SYM o SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
        [wordsTheory.w2n_w2w] o AP_TERM ``w2n:word64 -> num``)) >>
  asm_simp_tac bool_ss [table_result_bits] >>
  qabbrev_tac `j = w2n (((8 * (b DIV 8) + 7) >< (8 * (b DIV 8))) (w2w full_indices:α word):word8)` >>
  Cases_on `j < regs * 16` >> simp[]
  >- (`8 * j + 8 ≤ dimindex(:β)` by decide_tac >>
      asm_simp_tac (srw_ss()) [table_extract_bit, table_byte_lookup] >>
      `j < 16 * regs ∧ b MOD 8 + 8 * j = 8 * j + b MOD 8` by decide_tac >>
      qpat_x_assum `∀j c. _ ⇒ _` (qspecl_then [`j`, `b MOD 8`] mp_tac) >>
      asm_simp_tac (srw_ss()) [arithmeticTheory.DIVISION]) >>
  `regs * 16 ≤ j ∧ b DIV 8 < 16 ∧ 8 * (b DIV 8) + b MOD 8 = b` by decide_tac >>
  asm_simp_tac (srw_ss()) [table_byte_miss, table_byte_bit, table_w2w_bit, arithmeticTheory.DIVISION]
QED

open aslSimCryptoLib

Theorem table_check_fp[local]:
  arm64_asl_ok asl ∨ arm64_asl_full asl ⇒
  CheckFPAdvSIMDEnabled64 ()
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (),
    asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >>
  TRY (`((34 >< 34) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) @@
        ((27 >< 27) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) ≠ (3w:word2)`
       by (irule no_host_guard >>
           fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def])) >>
  NONSECURE_VREG_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[arm64AslTheory.update_lambda]
QED

Theorem table_vread[local]:
  (width = 64 ∨ width = 128) ⇒
  (V_read (&w2n (n:word5)) width : (regstate,α word,exception) monadS) =
  bind (read_regS Z_ref) (λzs. returnS (subrange_vec_dec (access_list_dec zs (&w2n n)) (width - 1) 0))
Proof
  rpt strip_tac >>
  `w2n n ≤ 31` by (Cases_on `n` >> fs[] >> decide_tac) >>
  asm_simp_tac (srw_ss()) [armv9_p4Theory.V_read_def, sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.assert_expS_def, bind_return_fail,
       integerTheory.INT_GE]
QED

fun table_loop_eq dims regs =
  let
    val width = fcpSyntax.mk_int_numeric_type dims
    val table_width = fcpSyntax.mk_int_numeric_type (regs * 128)
    val upper = EVAL ``&(^(numSyntax.term_of_int (dims div 8 - 1))):int`` |> rhs o concl
    val size = EVAL ``&(^(numSyntax.term_of_int (regs * 16))):int`` |> rhs o concl
    val xs = EVAL ``index_list 0 ^upper 1`` |> rhs o concl
    val rule = INST_TYPE [alpha |-> width, beta |-> table_width] table_loop
      |> INST [``size:int`` |-> size, ``xs:int list`` |-> xs]
  in
    MP rule (EQT_ELIM (EVAL (lhand (concl rule))))
    |> CONV_RULE (DEPTH_CONV ETA_CONV)
  end

val table_loop_eqs =
  List.concat (map (fn dims => map (table_loop_eq dims) [1, 2, 3, 4]) [64, 128])

Theorem table_uncurry_snd[local]:
  UNCURRY (λa b. f b) xs = f (SND xs)
Proof
  Cases_on `xs` >> simp[]
QED

val table_bind_simps =
  [listTheory.list_case_def, pairTheory.UNCURRY, table_uncurry_snd, bind_return_fail,
   sail2_concurrency_interfaceTheory.bind_def, undefined_overrideTheory.undefined_int0_def,
   armv9_p1Theory.Zeros_def, sail2_operators_mwordsTheory.zeros_def]

fun table_exec_eq dims regs =
  let
    val ty = fcpSyntax.mk_int_numeric_type dims
    val exec = INST_TYPE [mk_vartype "'datasize" |-> ty]
      armv9_p31Theory.execute_aarch64_instrs_vector_transfer_vector_table_def
      |> SPEC_ALL
    val (_, args) = strip_comb (lhs (concl exec))
    fun int k = rhs (concl (EVAL ``&(^(numSyntax.term_of_int k)):int``))
    fun at (i, t) = List.nth (args, i) |-> t
    val concrete = INST (map at [(1,boolSyntax.mk_itself ty), (2,int (dims div 8)),
                                  (6,int regs)]) exec
    val lists = map (fn upper => EVAL ``index_list 0 ^(int upper) 1``)
      [0, 1, 2, 3, 7, 15]
    fun unroll 0 = ALL_CONV
      | unroll n =
          PURE_ONCE_REWRITE_CONV [foreachM_rw] THENC SIMP_CONV bool_ss table_bind_simps
          THENC unroll (n - 1)
  in
    CONV_RULE (RHS_CONV
      (SIMP_CONV (bool_ss ++ intReduce.INT_REDUCE_ss ++ wordsLib.SIZES_ss)
        ([LET_THM, sail2_valuesTheory.size_itself_int_def,
          lem_machine_wordTheory.size_itself_def] @ lists) THENC
       DEPTH_CONV ETA_CONV THENC
       PURE_REWRITE_CONV table_loop_eqs THENC
       unroll (regs + 1))) concrete
  end

val table_exec_eqs =
  List.concat (map (fn dims => map (table_exec_eq dims) [1, 2, 3, 4]) [64, 128])

val table_read_eqs =
  map (fn w =>
    let val th = INST [``width:int`` |-> w] table_vread
    in MP th (EQT_ELIM (EVAL (lhand (concl th)))) end) [``64:int``, ``128:int``]

val table_cmp = aslEvalLib.exec_cmp_with
  (v_set :: ``fmod_int`` :: ``update_subrange_vec_dec`` :: ``V_read`` ::
   ``CheckFPAdvSIMDEnabled64`` ::
   map crypto_equation_head table_exec_eqs)
  (fn cmp => computeLib.scrub_const cmp ``table_result``
    |> computeLib.add_thms (table_exec_eqs @
       table_read_eqs @ [fmod_int_w2n_5, fmod_int_w2n_5_add, Num_ABS_31_w2n, vreg_index_lt, vreg_index_nonneg]))
val TABLE_READ_TAC =
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    (table_read_eqs @
     [sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
      sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def, armv9_typesTheory.Z_ref_def,
      sail2_concurrency_interfaceTheory.bind_def, combinTheory.UPDATE_EQ,
      integerTheory.INT_OF_NUM, sail2_valuesTheory.nat_of_int_def, table_check_fp,
      access_list_dec_32, SIMP_RULE (srw_ss()) [] (Q.ISPEC `n:word5` wordsTheory.w2n_lt),
      fmod_int_w2n_5_add, word_add_n2w_assoc])

val table_route_cmp = crypto_compset
  [``armv9_p31$decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table``,
   ``armv9_p31$decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table``] []

val table_route_form = computeLib.WEAK_CBV_CONV table_route_cmp
  ``DecodeA64 pc
      (w2w (d:word5) || w2w (m:word5) << 16 || w2w (n:word5) << 5 ||
       (w2w (qbit:word1) << 30 || w2w (opbit:word1) << 12 ||
        w2w (length:word2) << 13 || 0x0e000000w))
      (asl with regstate := asl.regstate with
       <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)``

val table_routes = List.concat (List.tabulate (4, fn len =>
  let val length = wordsSyntax.mk_word (Arbnum.fromInt len, Arbnum.fromInt 2)
  in List.concat (map (fn qbit => map (fn opbit =>
    INST [``qbit:word1`` |-> qbit, ``opbit:word1`` |-> opbit, ``length:word2`` |-> length]
      table_route_form
    |> CONV_RULE (LHS_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV wordsLib.WORD_GROUND_CONV))))
    |> CONV_RULE (RHS_CONV (computeLib.WEAK_CBV_CONV table_route_cmp)))
    [``0w:word1``, ``1w:word1``]) [``0w:word1``, ``1w:word1``]) end))

fun table_value_rule dims regs =
  let
    val lanes = numSyntax.term_of_int (dims div 8)
    val count = numSyntax.term_of_int regs
    val th = INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type dims,
                        beta |-> fcpSyntax.mk_int_numeric_type (regs * 128)] table_result_value
      |> INST [``nlanes:num`` |-> lanes, ``regs:num`` |-> count]
    val list = EVAL ``MAP int_of_num (GENLIST I ^lanes)``
  in
    CONV_RULE (BINOP_CONV (SIMP_CONV
      (bool_ss ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss ++ wordsLib.SIZES_ss)
      [list, wordsTheory.w2w_id])) th
  end

val table_value_rules =
  List.concat (map (fn dims => map (table_value_rule dims) [1, 2, 3, 4]) [64, 128])

val table_pack_rules = List.tabulate (4, fn k =>
  INST [``k:num`` |-> numSyntax.term_of_int k] table_pack_byte_bit
  |> SIMP_RULE (bool_ss ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss) [])

val TABLE_AGREE_TAC =
  rpt strip_tac >>
  Cases_on `j < 16` >> Cases_on `j < 32` >> Cases_on `j < 48` >>
  full_simp_tac (srw_ss() ++ numSimps.ARITH_ss ++ wordsLib.SIZES_ss)
    (table_pack_rules @ [simd_table_byte_def, LET_THM, table_byte_bit,
     DECIDE ``j - k < 16 ⇔ j < k + 16:num``]) >>
  rpt (AP_THM_TAC ORELSE AP_TERM_TAC) >> decide_tac

Theorem asl_sim_table_16b[local]:
  asl_sim_both (SimdTable T op len d n m)
Proof
  Cases_on `op` >> wordsLib.Cases_on_word_value `len` >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def] >>
  CHANGED_TAC (PURE_REWRITE_TAC table_routes) >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  NONSECURE_VREG_TAC >>
  Lib.with_flag (aslEvalLib.exec_compset, table_cmp) STEP_TAC >>
  TABLE_READ_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [simd_table_value_def, LET_THM, access_list_dec_32, aslMemLib.extract_w2w_64_128,
                    simd_extract_zext, wordsTheory.WORD_ALL_BITS] >>
  FIRST (map MATCH_MP_TAC table_value_rules) >>
  simp[wordsTheory.w2w_0] >>
  TABLE_AGREE_TAC
QED

Theorem asl_sim_table_8b[local]:
  asl_sim_both (SimdTable F op len d n m)
Proof
  Cases_on `op` >> wordsLib.Cases_on_word_value `len` >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def] >>
  CHANGED_TAC (PURE_REWRITE_TAC table_routes) >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  NONSECURE_VREG_TAC >>
  Lib.with_flag (aslEvalLib.exec_compset, table_cmp) STEP_TAC >>
  TABLE_READ_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [simd_table_value_def, LET_THM, access_list_dec_32, aslMemLib.extract_w2w_64_128,
                    simd_extract_zext, wordsTheory.WORD_ALL_BITS] >>
  FIRST (map MATCH_MP_TAC table_value_rules) >>
  simp[wordsTheory.w2w_0] >>
  TABLE_AGREE_TAC
QED

Theorem asl_sim_simd_table:
  asl_sim_both (SimdTable q op len d n m)
Proof
  Cases_on `q` >> simp[asl_sim_table_16b, asl_sim_table_8b]
QED
