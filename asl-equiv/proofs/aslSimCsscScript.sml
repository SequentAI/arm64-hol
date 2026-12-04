(* Full-profile simulation of the common short sequence instructions. *)
Theory aslSimCssc
Ancestors aslStep aslLemmas aslSimBitOp arm64Isa integer_word words bit
Libs aslEvalLib wordsLib intLib

Triviality bit_count_result32:
  (w2w (n2w (bit_count (x:word32)) : word32) : word64) = n2w (bit_count x)
Proof
  `∀n. bit_count_upto n x ≤ n` by
    (Induct >> simp[bit_count_upto_0, bit_count_upto_SUC] >> IF_CASES_TAC >> simp[]) >>
  `bit_count x < dimword(:32)` by
    (simp[bit_count_def] >> first_x_assum (qspec_then `32` mp_tac) >> decide_tac) >>
  simp[w2w_def, w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Triviality cssc_abs_word:
  (i2w (ABS (w2i (x:α word))) : α word) = word_abs x
Proof
  `¬(ABS (w2i x) < 0)` by (mp_tac (Q.SPEC `w2i x` integerTheory.INT_ABS_POS) >> intLib.ARITH_TAC) >>
  simp[i2w_def, word_abs_w2i]
QED

Triviality cssc_abs_lanes:
  cssc_unary_value T CsscAbs x = word_abs x ∧
  cssc_unary_value F CsscAbs x = w2w (word_abs (w2w x : word32))
Proof
  simp[cssc_unary_value_def, signed_lane_def, lane_def,
       word_abs_def, GSYM word_msb_neg, word_msb_def] >>
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_cssc_unary:
  asl_sim_both (CsscUnary sf op d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `op` >> Cases_on `sf` >> Cases_on `d = 31w` >>
  Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, cssc_unary_base_def, flag_field_def, reg_fields_def,
       insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: cssc_abs_word :: cssc_abs_lanes :: aslEvalLib.rel_simps) >>
   simp[cssc_unary_value_def, lane_size_def, bit_op_value_def, i2w_pos,
        bit_count_result32, SIMP_RULE bool_ss [REFL_CLAUSE] (Q.SPEC `0w` bit_count_is_zero),
        leading_zeros_low32,
        count_result32, reverse_result32, reverse_result64, w2w_0, word_reverse_0,
        BIT_REVERSE_def])
QED

Triviality sign_extend_word:
  dimindex(:α) ≤ dimindex(:β) ⇒ (i2w (w2i (w:α word)) : β word) = sw2sw w
Proof
  metis_tac[sw2sw_i2w, i2w_w2i, w2i_ge, w2i_le]
QED

Triviality cssc_signed_cast:
  dimindex(:α) ≤ dimindex(:β) ⇒ w2i (sw2sw (w:α word) : β word) = w2i w
Proof
  strip_tac >>
  `INT_MIN (:β) ≤ w2i w ∧ w2i w ≤ INT_MAX (:β)` by
    metis_tac[INT_MIN_MONOTONIC, INT_MAX_MONOTONIC, w2i_ge, w2i_le,
              integerTheory.INT_LE_TRANS] >>
  simp[GSYM sign_extend_word, w2i_i2w]
QED

Triviality cssc_signed_imm:
  (i2w (w2i (x:word8)) : word64) = sw2sw x ∧
  (i2w (w2i x) : word32) = w2w (sw2sw x : word64)
Proof
  simp[GSYM sign_extend_word, w2w_i2w]
QED

Triviality cssc_signed_imm32:
  w2i (w2w (sw2sw (x:word8) : word64) : word32) = w2i x
Proof
  `(w2w (sw2sw x : word64) : word32) = sw2sw x` by blastLib.BBLAST_TAC >>
  simp[cssc_signed_cast]
QED

Triviality w2n_low32:
  w2n ((31 -- 0) (x:word64)) = w2n (w2w x : word32)
Proof
  `((31 -- 0) x:word64) = w2w (w2w x : word32)` by blastLib.BBLAST_TAC >>
  PURE_ASM_REWRITE_TAC [] >> CONV_TAC (LHS_CONV (REWR_CONV w2n_w2w)) >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) []
QED

Triviality w2n_widen:
  dimindex(:α) ≤ dimindex(:β) ⇒ w2n ((w2w (x:α word)):β word) = w2n x
Proof
  strip_tac >> ONCE_REWRITE_TAC [w2n_w2w] >> asm_rewrite_tac[]
QED

Triviality w2w_low32:
  (w2w ((31 -- 0) (x:word64)) : word32) = w2w x
Proof
  blastLib.BBLAST_TAC
QED

Triviality bits_imm8:
  (63 -- 0) (x:word8) = x ∧ (31 -- 0) x = x
Proof
  conj_tac >> blastLib.BBLAST_TAC
QED

val min_max_simps = [
  cssc_min_max_def, cssc_signed_cast, cssc_signed_imm, cssc_signed_imm32,
  lane_def, signed_lane_def,
  armv9_p1Theory.max_int_def, integerTheory.INT_MIN, integerTheory.INT_LE,
  i2w_w2i, w2w_i2w, WORD_LEi, WORD_LTi, WORD_LS, WORD_LO, lemTheory.w2ui_def,
  w2w_w2w, w2w_0, word_0_w2i, w2n_widen, w2n_low32, w2w_low32, bits_imm8,
  i2w_pos, w2w_n2w]

Theorem asl_sim_cssc_min_max_imm:
  asl_sim_both (CsscMinMaxImm sf op d n imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `op` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def,
       word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: aslEvalLib.rel_simps) >>
   simp min_max_simps >> rpt strip_tac >>
   rpt (IF_CASES_TAC >> gvs min_max_simps) >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_cssc_min_max_reg:
  asl_sim_both (CsscMinMaxReg sf op d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `op` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: aslEvalLib.rel_simps) >>
   simp min_max_simps >> rpt strip_tac >>
   rpt (IF_CASES_TAC >> gvs min_max_simps) >>
   TRY (qpat_x_assum `(w2w (_:word64):word32) = 0w` mp_tac) >>
   blastLib.BBLAST_TAC)
QED
