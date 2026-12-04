(* The Armv9.4-A simulation of CRC32 and CRC32C. *)
Theory aslSimCrc
Ancestors aslStep aslLemmas arm64Isa arm64Crypto
Libs aslEvalLib

Theorem crc_source_extract[local]:
  ((7 >< 0) (w : word64) : word8) = w2w w ∧
  ((15 >< 0) w : word16) = w2w w
Proof
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_crc32_both:
  asl_sim_both (Crc32 castagnoli size d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  TRY (`asl.regstate.vector_259_bool_reg "FeatureImpl" = asl_features`
    by fs[arm64_asl_ok_def, armv9_typesTheory.FeatureImpl_ref_def]) >>
  TRY (`asl.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94`
    by fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def]) >>
  Cases_on `castagnoli` >> wordsLib.Cases_on_word_value `size` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   CONV_TAC (ONCE_DEPTH_CONV
     (fn tm => if can (match_term ``DecodeA64 _ _``) tm
               then CHANGED_CONV aslEvalLib.CEVAL tm else raise UNCHANGED)) >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_REWRITE_TAC[asl_features_eq, asl_features_v94_eq] >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: crc32_value_def :: crc_source_extract :: aslEvalLib.rel_simps) >>
   simp[crc32_bits_cast, wordsTheory.w2w_0] >>
   rpt strip_tac >> TRY IF_CASES_TAC >> gvs[word5_eq_n2w])
QED

Theorem asl_sim_crc32 = aslEvalLib.pilot_simulation asl_sim_crc32_both
