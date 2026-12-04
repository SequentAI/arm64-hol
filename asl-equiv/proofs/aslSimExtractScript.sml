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
  conj_tac >> rpt strip_tac
  >- (mp_tac (Q.INST [`hi` |-> `a`, `lo` |-> `b`]
        (INST_TYPE [alpha |-> ``:64``, beta |-> ``:128``] aslLemmasTheory.extract_word_concat)) >>
      asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
        [DECIDE ``(k:num) + 64 - 1 = k + 63``]) >>
  mp_tac (INST [``hi:word32`` |-> ``w2w (a:word64) : word32``,
                ``lo:word32`` |-> ``w2w (b:word64) : word32``]
    (INST_TYPE [alpha |-> ``:32``, beta |-> ``:64``] aslLemmasTheory.extract_word_concat)) >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [DECIDE ``(k:num) + 32 - 1 = k + 31``] >>
  disch_then SUBST1_TAC >>
  simp_tac (srw_ss()) [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `k + x < 64 ∧ x - (32 - k) < 32` by decide_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.word_lsl_def, wordsTheory.word_lsr_def,
     wordsTheory.word_or_def] >>
  Cases_on `k + x < 32` >> asm_rewrite_tac []
QED

Theorem extract_guard[local]:
  w2n (k:word6) + 63 < 128 ∧ (¬word_bit 5 k ⇒ w2n k + 31 < 64)
Proof
  mp_tac word6_index_bounds >> decide_tac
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

Theorem asl_sim_extract_both:
  asl_sim_both (Extract sf d n m amount)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [amount_top_bit, word1_flag] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC (bool_ss ++ numSimps.ARITH_ss)
     [word6_index_bounds, extract_guard, extract_index, integerTheory.INT_ADD, integerTheory.INT_LE,
      integerTheory.INT_LT, integerTheory.INT_SUB] >>
   ASM_SIMP_TAC bool_ss [extract_int_guard] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   ASM_SIMP_TAC bool_ss [extract_int_guard] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: lane_size_def :: aslEvalLib.rel_simps) >>
   simp[extract_concat, word6_index_bounds,
        SIMP_RULE (srw_ss()) [wordsTheory.w2w_0]
          (Q.SPEC `0w` (CONJUNCT2 extract_concat)),
        SIMP_RULE (srw_ss()) [wordsTheory.w2w_0]
          (Q.SPECL [`a`, `0w`] (CONJUNCT2 extract_concat))])
QED

Theorem asl_sim_extract = aslEvalLib.pilot_simulation asl_sim_extract_both
