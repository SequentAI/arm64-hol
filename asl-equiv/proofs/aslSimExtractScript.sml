(* The Armv9.4-A simulation of EXTR. *)
Theory aslSimExtract
Ancestors aslStep arm64Isa
Libs aslEvalLib intLib

Theorem extract_concat[local]:
  (∀a b : word64. k < 64 ⇒
     ((k + 63 >< k) ((a @@ b) : word128) : word64) = (b >>> k || a << (64 - k))) ∧
  (∀a b : word64. k < 32 ⇒
     ((k + 31 >< k) (((w2w a : word32) @@ (w2w b : word32)) : word64) : word32) =
     w2w ((w2w (w2w b : word32) : word64) >>> k || a << (32 - k)))
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
     wordsTheory.word_concat_def, wordsTheory.word_join_def, fcpTheory.index_sum,
     wordsTheory.w2w, wordsTheory.word_lsl_def, wordsTheory.word_lsr_def, wordsTheory.word_or_def,
     LET_THM] >>
  TRY (Cases_on `k + x < 128`) >>
  TRY (Cases_on `k + x < 64`) >>
  TRY (Cases_on `k + x < 32`) >>
  TRY (decide_tac) >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, GSYM arithmeticTheory.NOT_LESS, LET_THM] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem top_bit_32[local]:
  (amount : word6) ' 5 ⇔ word_bit 5 amount
Proof
  simp[wordsTheory.word_bit_def]
QED

Theorem extract_range[local]:
  w2n (k:word6) < 64 ∧ (¬word_bit 5 k ⇒ w2n k < 32)
Proof
  conj_tac >- (mp_tac (INST_TYPE [alpha |-> ``:6``] wordsTheory.w2n_lt) >> simp[]) >>
  simp[w2n_lt_word_lo] >> blastLib.BBLAST_TAC
QED

Theorem extract_guard[local]:
  w2n (k:word6) + 63 < 128 ∧ (¬word_bit 5 k ⇒ w2n k + 31 < 64)
Proof
  mp_tac extract_range >> decide_tac
QED

Theorem extract_int_guard[local]:
  (&w2n (k:word6) + 64 − 1 < 128 : int) ∧
  (¬word_bit 5 k ⇒ (&w2n k + 32 − 1 < 64 : int))
Proof
  Cases_on `word_bit 5 (k : word6)` >> mp_tac extract_guard >>
  ASM_REWRITE_TAC[] >> intLib.ARITH_TAC
QED

Theorem extract_index[local]:
  w2n (k:word6) + n < m ⇒
  &w2n k + &n < (&m:int) ∧ Num (ABS (&w2n k + &n)) = w2n k + n
Proof
  simp[integerTheory.INT_ADD, integerTheory.INT_LT]
QED

Theorem asl_sim_extract:
  asl_sim (Extract sf d n m amount)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_decode >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [top_bit_32, word1_flag] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC (bool_ss ++ numSimps.ARITH_ss)
     [extract_range, extract_guard, extract_index, integerTheory.INT_ADD, integerTheory.INT_LE,
      integerTheory.INT_LT, integerTheory.INT_SUB] >>
   ASM_SIMP_TAC bool_ss [extract_int_guard] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   ASM_SIMP_TAC bool_ss [extract_int_guard] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: lane_size_def :: aslEvalLib.rel_simps) >>
   simp[extract_concat, extract_range,
        SIMP_RULE (srw_ss()) [wordsTheory.w2w_0]
          (Q.SPEC `0w` (CONJUNCT2 extract_concat)),
        SIMP_RULE (srw_ss()) [wordsTheory.w2w_0]
          (Q.SPECL [`a`, `0w`] (CONJUNCT2 extract_concat))])
QED
