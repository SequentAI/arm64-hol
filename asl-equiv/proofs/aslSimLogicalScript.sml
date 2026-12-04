(* The Armv9.4-A simulation of shifted-register logical instructions. *)
Theory aslSimLogical
Ancestors aslStep aslLemmas arm64Isa bitstring
Libs aslEvalLib

Theorem amount_lt32[local]:
  ¬word_bit 5 (amount : word6) ⇔ w2n amount < 32
Proof
  mp_tac (blastLib.BBLAST_PROVE ``¬word_bit 5 (amount : word6) ⇔ amount <+ 32w``) >>
  simp[wordsTheory.WORD_LO]
QED

Theorem amount_lt64[local]:
  w2n (amount : word6) < 64
Proof
  mp_tac (INST_TYPE [alpha |-> ``:6``] wordsTheory.w2n_lt) >> simp[]
QED

Theorem rotate_word[local]:
  k < dimindex(:α) ⇒ (x : α word) #>> k = x >>> k || x << (dimindex(:α) - k)
Proof
  simp[word_ror_alt, arithmeticTheory.LESS_MOD] >>
  CONV_TAC (LHS_CONV (REWR_CONV wordsTheory.WORD_OR_COMM)) >> REFL_TAC
QED

Theorem asl_sim_logical_reg64_both[local]:
  asl_sim_both (LogicalReg T opc invert shift d n m amount)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `invert` >> wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   CONV_TAC (ONCE_DEPTH_CONV
     (fn tm => if can (match_term ``DecodeA64 _ _``) tm
               then CHANGED_CONV aslEvalLib.CEVAL tm else raise UNCHANGED)) >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [word1_flag, amount_top_bit] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: logical_value_def :: logical_flags_def :: shift_reg32_result ::
        lane_size_def :: lane_def :: aslEvalLib.rel_simps) >>
   fs[amount_lt32] >>
   simp[shift_reg_def, lane_def, signed_lane_def, lane_size_def,
        wordsTheory.ZERO_SHIFT, v2w_F, v2w_T,
        wordsTheory.WORD_AND_CLAUSES, wordsTheory.WORD_OR_CLAUSES, wordsTheory.WORD_XOR_CLAUSES] >>
   simp[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_eq_n2w,
        wordsTheory.WORD_w2w_OVER_BITWISE, rotate_word, amount_lt64] >>
   asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
     [wordsTheory.word_msb_def, wordsTheory.word_bit_def, wordsTheory.w2w,
      wordsTheory.word_bits_def])
QED

Theorem asl_sim_logical_reg32_both[local]:
  asl_sim_both (LogicalReg F opc invert shift d n m amount)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `invert` >> wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   CONV_TAC (ONCE_DEPTH_CONV
     (fn tm => if can (match_term ``DecodeA64 _ _``) tm
               then CHANGED_CONV aslEvalLib.CEVAL tm else raise UNCHANGED)) >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [word1_flag, amount_top_bit] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: logical_value_def :: logical_flags_def :: shift_reg32_result ::
        lane_size_def :: lane_def :: aslEvalLib.rel_simps) >>
   fs[amount_lt32] >>
   simp[shift_reg_def, lane_def, signed_lane_def, lane_size_def,
        wordsTheory.ZERO_SHIFT, v2w_F, v2w_T,
        wordsTheory.WORD_AND_CLAUSES, wordsTheory.WORD_OR_CLAUSES, wordsTheory.WORD_XOR_CLAUSES] >>
   simp[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_eq_n2w,
        wordsTheory.WORD_w2w_OVER_BITWISE, rotate_word, amount_lt64] >>
   asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
     [wordsTheory.word_msb_def, wordsTheory.word_bit_def, wordsTheory.w2w,
      wordsTheory.word_bits_def, wordsTheory.word_and_def, wordsTheory.word_or_def,
      wordsTheory.word_xor_def, wordsTheory.word_1comp_def] >>
   simp[AC CONJ_ASSOC CONJ_COMM, AC DISJ_ASSOC DISJ_COMM, EQ_SYM_EQ] >>
   rpt strip_tac >> TRY IF_CASES_TAC >>
   TRY (qpat_assum `i < 64` (K (Cases_on `i < 32`))) >>
   asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
     [wordsTheory.w2w, wordsTheory.word_0,
      AC CONJ_ASSOC CONJ_COMM, AC DISJ_ASSOC DISJ_COMM, EQ_SYM_EQ])
QED

Theorem asl_sim_logical_reg_both:
  asl_sim_both (LogicalReg sf opc invert shift d n m amount)
Proof
  Cases_on `sf` >> simp[asl_sim_logical_reg32_both, asl_sim_logical_reg64_both]
QED

Theorem asl_sim_logical_reg = aslEvalLib.pilot_simulation asl_sim_logical_reg_both
