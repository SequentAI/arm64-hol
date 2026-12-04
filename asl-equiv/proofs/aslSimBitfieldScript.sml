(* The Armv9.4-A simulation of signed, unsigned and merging bitfield moves. *)
Theory aslSimBitfield
Ancestors aslStep aslLemmas arm64Isa bitstring
Libs aslEvalLib

Theorem bitfield_masks_ok[local]:
  sf ∨ ¬word_bit 5 imms ⇒ bit_masks_ok sf imms F
Proof
  Cases_on `sf` >> simp[bit_masks_ok_def, bit_mask_len_def]
QED

Theorem imm6_bounds[local]:
  w2n (b : word6) < 64 ∧ (¬word_bit 5 b ⇔ w2n b < 32)
Proof
  wordsLib.Cases_on_word_value `b` >> EVAL_TAC
QED

Theorem low32_pad[local]:
  (w2w (w2w (v : word32) : word64) : word32) = v
Proof
  blastLib.BBLAST_TAC
QED

Theorem low32_ones_complement[local]:
  (w2w (¬(v : word64)) : word32) = ¬(w2w v)
Proof
  blastLib.BBLAST_TAC
QED

Theorem word_bit_low32[local]:
  i < 32 ⇒ word_bit i (w2w (x : word64) : word32) = word_bit i x
Proof
  strip_tac >>
  `i ≤ 31 ∧ i < 64 ∧ i ≤ 63` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w]
QED

Theorem asl_sim_bitfield_both:
  asl_sim_both (Bitfield sf opc d n immr imms)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `opc` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   `bit_masks_ok T imms F` by simp[bit_masks_ok_def, bit_mask_len_def] >>
   TRY (`w2n imms < 32 ∧ w2n immr < 32` by fs[imm6_bounds]) >>
   TRY (`bit_masks_ok F imms F` by (irule bitfield_masks_ok >> fs[])) >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   CONV_TAC (ONCE_DEPTH_CONV
     (fn tm => if can (match_term ``DecodeA64 _ _``) tm
               then CHANGED_CONV aslEvalLib.CEVAL tm else raise UNCHANGED)) >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [amount_top_bit, imm6_bounds] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   simp_tac bool_ss [pairTheory.pair_CASE_def, pairTheory.ELIM_UNCURRY, LET_THM] >>
   ASM_SIMP_TAC bool_ss [execute_bitfield_sign32, lemTheory.w2ui_def] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   ASM_SIMP_TAC bool_ss [integerTheory.INT_LT, integerTheory.INT_LE, imm6_bounds,
                         arithmeticTheory.ZERO_LESS_EQ, bitfield_sign64, bitfield_sign32,
                         wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES,
                         wordsTheory.WORD_AND_CLAUSES, wordsTheory.ZERO_SHIFT] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: bitfield_value_def :: bitfield_sign_fill_def :: rotate_lane_def ::
        lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> TRY IF_CASES_TAC >> gvs[word5_eq_n2w] >>
   TRY (Cases_on `bit_masks T imms immr`) >>
   TRY (Cases_on `bit_masks F imms immr`) >>
   simp[low_word32] >>
   asm_simp_tac (srw_ss()) [GSYM wordsTheory.WORD_w2w_OVER_BITWISE,
                            low32_pad, low32_ones_complement, word_bit_low32] >>
   TRY IF_CASES_TAC >> gvs[low32_pad, low32_ones_complement, word_bit_low32])
QED

Theorem asl_sim_bitfield = aslEvalLib.pilot_simulation asl_sim_bitfield_both
