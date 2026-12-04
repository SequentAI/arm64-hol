(* The Armv9.4-A simulation of logical immediate instructions. *)
Theory aslSimImmediate
Ancestors aslStep aslLemmas arm64Isa bitstring
Libs aslEvalLib

Theorem asl_sim_logical_imm_both:
  asl_sim_both (LogicalImm sf opc N immr imms d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `N` >> wordsLib.Cases_on_word_value `opc` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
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
   ASM_REWRITE_TAC[] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   simp_tac bool_ss [pairTheory.pair_CASE_def, LET_THM] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: logical_value_def :: logical_flags_def ::
        lane_size_def :: lane_def :: aslEvalLib.rel_simps) >>
   simp[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_eq_n2w,
        wordsTheory.WORD_w2w_OVER_BITWISE, wordsTheory.WORD_AND_CLAUSES,
        wordsTheory.WORD_OR_CLAUSES, wordsTheory.WORD_XOR_CLAUSES, v2w_F, v2w_T] >>
   asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
     [wordsTheory.word_msb_def, wordsTheory.word_bit_def, wordsTheory.w2w,
      wordsTheory.word_bits_def, wordsTheory.word_and_def, wordsTheory.word_or_def,
      wordsTheory.word_xor_def] >>
   simp[AC CONJ_ASSOC CONJ_COMM, AC DISJ_ASSOC DISJ_COMM, EQ_SYM_EQ] >>
   rpt strip_tac >> TRY IF_CASES_TAC >>
   gvs[word5_eq_n2w, v2w_F, v2w_T, wordsTheory.word_0,
       AC CONJ_ASSOC CONJ_COMM, AC DISJ_ASSOC DISJ_COMM, EQ_SYM_EQ])
QED

Theorem asl_sim_logical_imm = aslEvalLib.pilot_simulation asl_sim_logical_imm_both
