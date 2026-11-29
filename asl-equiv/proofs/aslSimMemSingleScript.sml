(* Simulation of the A64 single-register loads and stores. *)
Theory aslSimMemSingle
Ancestors aslStep aslMemLemmas arm64Isa
Libs aslEvalLib aslMemLib

val rel_simps = aslEvalLib.rel_simps

Theorem asl_sim_ldr_w:
  asl_sim (MemImm F 1w 2w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, load_extend_read,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, arm64IsaTheory.low_mask_def] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_ldrsw:
  asl_sim (MemImm F 2w 2w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, load_extend_read,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, arm64IsaTheory.low_mask_def] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_ldrsb_w:
  asl_sim (MemImm F 3w 0w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, load_extend_read,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, arm64IsaTheory.low_mask_def] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_prfm:
  asl_sim (MemImm F 2w 3w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, load_extend_read,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, arm64IsaTheory.low_mask_def] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_ldr_x_pre:
  asl_sim (MemImm F 1w 3w t n (Unscaled PreIndex imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def,
       arm64IsaTheory.writeback_ok_def, arm64IsaTheory.writes_back_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, load_extend_read,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps)
QED

Theorem asl_sim_str_w:
  asl_sim (MemImm F 0w 2w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def,
       arm64IsaTheory.stored_value_def, arm64IsaTheory.gpr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   TRY (qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()])) >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >> aslMemLib.MEM_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[arm64IsaTheory.finish_mem_def, arm64IsaTheory.writes_back_def,
       write_bytes_fields] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs (write_bytes_fields :: rel_simps) >>
   (* The bytes the specification stores, as arm64-hol writes them. *)
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >> blastLib.BBLAST_TAC)
QED
