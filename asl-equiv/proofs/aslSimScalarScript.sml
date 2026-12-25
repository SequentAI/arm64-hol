(* The Armv9.4-A simulation of scalar instructions. *)
Theory aslSimScalar
Ancestors aslStep aslMemLemmas aslSimCryptoLemmas arm64Isa
Libs aslEvalLib intLib

Theorem page_mask[local]:
  (pc : word64) && ¬i2w 4095 = 0xFFFFFFFFFFFFF000w && pc
Proof
  REWRITE_TAC[integer_wordTheory.i2w_pos] >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_pc_address_both:
  asl_sim_both (PcAddress page d imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `page` >> Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs aslEvalLib.rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >> fs[page_mask] >>
   CONV_TAC (TRY_CONV (LHS_CONV (REWR_CONV wordsTheory.WORD_ADD_COMM))) >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_nop_both:
  asl_sim_both Nop
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  gvs[arm64IsaTheory.encode_def, arm64IsaTheory.execute_with_def] >>
  aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
  aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
  irule_at (Pos hd) EQ_REFL >>
  gvs aslEvalLib.rel_simps
QED

Theorem extract_low32_64[local]:
  w2w ((63 >< 0) (z : 2048 word) : word64) = (31 >< 0) z : word32
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem state_rel_vreg32[local]:
  state_rel s asl ⇒
  (31 >< 0) (EL (Num (ABS (31 − &w2n n)))
               (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word32 =
  w2w (s.vregs n)
Proof
  disch_then (mp_tac o Q.INST [`n` |-> `n`] o MATCH_MP state_rel_vreg64) >>
  disch_then (mp_tac o AP_TERM ``w2w : word64 -> word32``) >>
  simp[extract_low32_64] >> strip_tac >>
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

val rel_simps = aslEvalLib.rel_simps

Theorem asl_sim_fmov_x_both:
  asl_sim_both (SimdTransfer FmovX d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   PURE_REWRITE_TAC [integerTheory.INT_INJ,
     GSYM (SIMP_RULE bool_ss [EVAL ``31 < (32:num)``]
       (Q.INST [`k` |-> `31:num`] aslLemmasTheory.word5_eq_n2w))] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg64 >>
   gvs (arm64IsaTheory.simd_extract_def :: rel_simps))
QED

Theorem asl_sim_fmov_to_d_both:
  asl_sim_both (SimdTransfer FmovToD d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   (* The specification leaves open whether the bits above 64 are zeroed up
      to the maximum vector length or only up to the current one. *)
   Cases_on `ARB:bool` >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.gpr_def :: listTheory.LENGTH_LUPDATE :: rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE, listTheory.EL_LUPDATE,
      w2w_write_low64, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS])
QED

Theorem asl_sim_fmov_w_both:
  asl_sim_both (SimdTransfer FmovW d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, simd_transfer_base_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg32 >>
   gvs (simd_extract_def :: aslEvalLib.rel_simps))
QED

Triviality extract_high128:
  (127 >< 64) ((127 >< 0) (z:2048 word):word128) =
    ((127 >< 64) z :word64)
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Triviality state_rel_vreg_high:
  state_rel s asl ⇒
  (127 >< 64) (EL (31 - w2n n)
               (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word64 =
  lane64 1 (s.vregs n)
Proof
  strip_tac >> drule crypto_vreg_read >> strip_tac >>
  first_x_assum (qspec_then `n` (mp_tac o AP_TERM ``(127 >< 64) : word128 -> word64``)) >>
  simp[extract_high128, crypto_lane_extract]
QED

Triviality bit_ones96:
  j < 96 ⇒ BIT j 79228162514264337593543950335
Proof
  strip_tac >> `79228162514264337593543950335 = (2:num) EXP 96 - 1` by simp[] >>
  pop_assum SUBST1_TAC >> rewrite_tac[bitTheory.BIT_EXP_SUB1] >> simp[]
QED

Triviality write_low32:
  (w2w (word_modify (λi. COND (i ≤ 31) ((v:word32) ' i))
    (¬(i2w 79228162514264337593543950335 ≪ 32) && (z:2048 word))) : word128) = w2w v
Proof
  `i2w 79228162514264337593543950335 : 2048 word = n2w 79228162514264337593543950335`
    by simp[integer_wordTheory.i2w_def] >>
  pop_assum SUBST1_TAC >>
  srw_tac[fcpLib.FCP_ss, wordsLib.SIZES_ss]
    [wordsTheory.w2w, wordsTheory.word_modify_def, wordsTheory.word_and_def,
     wordsTheory.word_1comp_def, wordsTheory.word_lsl_def] >>
  `i < 2048` by fs[] >>
  Cases_on `i ≤ 31` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ ARITH_ss)
    [wordsTheory.word_index, DECIDE ``i < 128 ∧ ¬(i:num ≤ 31) ⇒ i − 32 < 96``,
     bit_ones96]
QED

Theorem asl_sim_fmov_to_s_both:
  asl_sim_both (SimdTransfer FmovToS d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   (* The specification leaves open whether the bits above 32 are zeroed up
      to the maximum vector length or only up to the current one. *)
   Cases_on `ARB:bool` >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.gpr_def :: listTheory.LENGTH_LUPDATE :: rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE, listTheory.EL_LUPDATE,
      write_low32, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS])
QED

Theorem asl_sim_fmov_high_to_x_both:
  asl_sim_both (SimdTransfer FmovHighToX d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg_high >>
   gvs (arm64IsaTheory.simd_extract_def :: extract_high128 :: Num_ABS_31_w2n :: rel_simps))
QED

Theorem asl_sim_fmov_x_to_high_both:
  asl_sim_both (SimdTransfer FmovXToHigh d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac crypto_vreg_read >> imp_res_tac state_rel_vreg64 >>
  imp_res_tac state_rel_gpr >>
  Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   (* The specification leaves open whether the bits above 128 are zeroed up
      to the maximum vector length or only up to the current one. *)
   Cases_on `ARB:bool` >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.gpr_def :: listTheory.LENGTH_LUPDATE :: rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE, listTheory.EL_LUPDATE,
      crypto_write128, crypto_concat_lanes, arm64CryptoTheory.lane64_def,
      w2w_write_low64, wordsTheory.w2w_id, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS])
QED

Theorem asl_sim_simd_transfer_both:
  asl_sim_both (SimdTransfer opn d n)
Proof
  Cases_on `opn` >>
  simp[asl_sim_fmov_w_both, asl_sim_fmov_x_both, asl_sim_fmov_to_d_both,
       asl_sim_fmov_to_s_both, asl_sim_fmov_high_to_x_both, asl_sim_fmov_x_to_high_both]
QED

Theorem toString_30[local]:
  num_to_dec_string n = "30" ⇔ n = 30
Proof
  CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV (GSYM (EVAL ``num_to_dec_string 30``))))) >>
  ACCEPT_TAC (SPECL [``n : num``, ``30 : num``] ASCIInumbersTheory.toString_inj)
QED

(* EffectiveTBI selects TBI0 or TBI1 using bit 55 of the target address.
   Evaluation reads the selected bit after this split. *)
val tbi_guard = ``n2w (l2n 2 (bitify [] [(address : word64) ' 55])) = (1w : word1)``

fun split_guard_tac pattern (asms, goal) =
  case total (find_term (can (match_term pattern))) goal of
    SOME guard => ASM_CASES_TAC guard (asms, goal)
  | NONE => ALL_TAC (asms, goal)

Theorem asl_sim_branch_imm_both:
  asl_sim_both (BranchImm link imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `link` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (branch_def :: aslEvalLib.rel_simps) >>
   simp[toString_30, EVAL ``i2w 4 : word64``] >>
   blastLib.BBLAST_TAC)
QED

Theorem branch_reg_index[local]:
  w2n (n : word5) = k ⇒ r (n2w k : word5) = r n
Proof
  strip_tac >> qpat_x_assum `w2n n = k` (SUBST1_TAC o SYM) >> simp[]
QED

Theorem asl_sim_branch_reg_both:
  i = Br n ∨ i = Blr n ∨ i = Ret n ⇒ asl_sim_both i
Proof
  rw[] >> rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `n = 31w` >> Cases_on `asl.regstate.bool_reg "InGuardedPage"` >>
  Cases_on `&w2n (n : word5) = (16 : int) ∨ &w2n n = 17` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC bool_ss [integerTheory.INT_INJ] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: aslEvalLib.rel_simps) >>
   simp[toString_30, EVAL ``i2w 4 : word64``] >>
   ASM_SIMP_TAC (srw_ss())
     [SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `16`] branch_reg_index),
      SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `17`] branch_reg_index)])
QED

Theorem asl_sim_bcond_both:
  asl_sim_both (BCond cond imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `condition_holds cond s.nzcv` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC bool_ss [condition_holds_flags] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (branch_def :: aslEvalLib.rel_simps) >>
   blastLib.BBLAST_TAC)
QED

(* Simplification can choose the witness once execution gives a singleton. *)
fun while_simulating tac (asms, goal) =
  if is_exists goal then tac (asms, goal) else ALL_TAC (asms, goal)

val exec_sim_tac = while_simulating aslEvalLib.EXEC_STEP_TAC
val choose_sim_result_tac = while_simulating (irule_at (Pos hd) EQ_REFL)

Theorem asl_sim_compare_branch_both:
  asl_sim_both (CompareBranch sf nz t imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `lane sf (gpr functional_storage s t) = 0w` >>
  Cases_on `sf` >> Cases_on `nz` >> Cases_on `t = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def,
       gpr_def, lane_def, functional_storage_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC bool_ss [low_word32] >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   split_guard_tac tbi_guard >>~-
   ([`state_rel _ _`],
    ASM_REWRITE_TAC [] >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    split_guard_tac tbi_guard >>
    ASM_REWRITE_TAC [] >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
    choose_sim_result_tac >>
    gvs (branch_def :: aslEvalLib.rel_simps) >>
    blastLib.BBLAST_TAC))
QED

Theorem asl_sim_add_carry_both:
  asl_sim_both (AddCarry sf sub setflags d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `setflags` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (write_arith_def :: arm_add_with_carry_def :: gpr_def :: word1_flag ::
        EVAL ``(-1w : word64)`` :: EVAL ``(-1w : word32)`` ::
        aslEvalLib.rel_simps))
QED

Theorem asl_sim_move_wide_both:
  asl_sim_both (MoveWide sf opc hw d imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `hw` >> Cases_on `d = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def,
       wordsTheory.word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   PURE_REWRITE_TAC [armv9_p32Theory.DecodeA64_def, LET_THM] >>
   SIMP_TAC (bool_ss ++ intReduce.INT_REDUCE_ss)
     [sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
      combinTheory.I_THM, integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT] >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   SIMP_TAC (bool_ss ++ wordsLib.WORD_ss) [] >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >> blastLib.BBLAST_TAC)
QED

Theorem test_branch_index[local]:
  (word_bit 5 (b : word6) ⇒ ((1w : word1) @@ (w2w b : word5)) = b) ∧
  (¬word_bit 5 b ⇒ ((0w : word1) @@ (w2w b : word5)) = b)
Proof
  conj_tac >- blastLib.BBLAST_TAC >> blastLib.BBLAST_TAC
QED

Theorem test_branch_access[local]:
  ∀n p. n < p ⇒
  nat_of_int (&p - 1 - &n) = p - 1 - n ∧
  Num (ABS (&p - 1 - &n)) = p - 1 - n ∧
  p - 1 - n < p ∧ p - 1 - (p - 1 - n) = n
Proof
  rpt strip_tac >>
  `&p - 1 - &n = &(p - 1 - n) : int` by intLib.ARITH_TAC >>
  simp[sail2_valuesTheory.nat_of_int_def, integerTheory.int_ge] >>
  decide_tac
QED

Theorem test_branch_abs[local]:
  (w2n (b : word6) < 32 ⇒
    Num (ABS (31 − &w2n b)) = 31 − w2n b ∧
    31 − w2n b < 32 ∧ 32 − 1 − (31 − w2n b) = w2n b) ∧
  (Num (ABS (63 − &w2n b)) = 63 − w2n b ∧
   63 − w2n b < 64 ∧ 64 − 1 − (63 − w2n b) = w2n b)
Proof
  mp_tac (Q.SPECL [`w2n (b : word6)`, `32`] test_branch_access) >>
  mp_tac (Q.SPECL [`w2n (b : word6)`, `64`] test_branch_access) >>
  simp[word6_index_bounds]
QED

Theorem test_branch_read[local]:
  (((63 >< 0) x : word64) ' (w2n (b : word6)) ⇔ word_bit (w2n b) (x : word64)) ∧
  (w2n b < 32 ⇒
   ((w2w x : word32) ' (w2n b) ⇔ word_bit (w2n b) x))
Proof
  `((63 >< 0) x : word64) = x` by blastLib.BBLAST_TAC >>
  `w2n b ≤ 63` by
    (mp_tac (Q.INST [`k` |-> `b`] (CONJUNCT1 word6_index_bounds)) >> decide_tac) >>
  simp[wordsTheory.w2w, wordsTheory.word_bit_def] >>
  rpt strip_tac >> simp[]
QED

Theorem test_branch_zero[local]:
  (∀b : word6. ¬((0w : word64) ' (w2n b))) ∧
  (∀b : word6. w2n b < 32 ⇒ ¬((0w : word32) ' (w2n b)))
Proof
  simp[wordsTheory.word_0, fcpTheory.FCP_BETA, word6_index_bounds]
QED

Theorem test_branch_bit[local]:
  ((vec_of_bits [bitU_of_bool b] : word1) = 1w ⇔ b) ∧
  ((vec_of_bits [bitU_of_bool b] : word1) = 0w ⇔ ¬b) ∧
  (bool_of_bitU (bitU_of_bool b) = SOME b) ∧
  ((v2w [b] : word1) = 1w ⇔ b) ∧ ((v2w [b] : word1) = 0w ⇔ ¬b)
Proof
  Cases_on `b` >> EVAL_TAC
QED

(* The split index is the low five bits of a six-bit variable. *)
fun TEST_BRANCH_FIELDS_CONV term =
  let
    val (high, low, encoding, _) = wordsSyntax.dest_word_extract term
    fun prove value = blastLib.BBLAST_PROVE (mk_eq (term, value))
  in
    if aconv high ``23 : num`` andalso aconv low ``19 : num`` then
      case List.find (fn v => type_of v = ``:word6``) (free_vars encoding) of
        SOME index => prove (mk_comb (``w2w : word6 -> word5``, index))
      | NONE => raise UNCHANGED
    else raise UNCHANGED
  end

Theorem asl_sim_test_branch_both:
  asl_sim_both (TestBranch nz bit t imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `word_bit 5 bit` >> Cases_on `nz` >>
  Cases_on `t = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def,
       gpr_def, functional_storage_def, wordsTheory.word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV THENC
            DEPTH_CONV TEST_BRANCH_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV THENC
            DEPTH_CONV TEST_BRANCH_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [low_word32, word1_flag, test_branch_index, word6_index_bounds,
                         test_branch_access, test_branch_abs, test_branch_bit, test_branch_zero,
                         test_branch_read, LET_THM, combinTheory.I_THM, integerTheory.INT_LT,
                         optionTheory.OPTION_MAP_DEF, optionTheory.option_case_def,
                         EVAL ``dimindex(:64)``, EVAL ``dimindex(:32)``] >>
   split_guard_tac ``word_bit (w2n (b : word6)) (x : word64)`` >>
   ASM_REWRITE_TAC [] >>
   TRY (qpat_x_assum `word_bit (w2n bit) _` kall_tac) >>
   TRY (qpat_x_assum `¬word_bit (w2n bit) _` kall_tac) >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   choose_sim_result_tac >>
   gvs (branch_def :: word1_flag :: wordsTheory.word_bit_def ::
        wordsTheory.WORD_ALL_BITS :: wordsTheory.w2w :: aslEvalLib.rel_simps) >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_scalar_cases_both:
  asl_sim_both (Br r) ∧ asl_sim_both (Blr r) ∧ asl_sim_both (Ret r) ∧
  asl_sim_both (BranchImm link disp) ∧ asl_sim_both (BCond cond off) ∧
  asl_sim_both (CompareBranch sf nz t bdisp) ∧ asl_sim_both (TestBranch nz bit t tdisp) ∧
  asl_sim_both (PcAddress page d imm) ∧
  asl_sim_both (AddCarry sf sub setflags d n m) ∧
  asl_sim_both (MoveWide sf opc hw d wimm) ∧
  asl_sim_both (SimdTransfer FmovW d n)
Proof
  simp[asl_sim_branch_reg_both, asl_sim_branch_imm_both, asl_sim_bcond_both,
       asl_sim_compare_branch_both, asl_sim_test_branch_both, asl_sim_pc_address_both, asl_sim_add_carry_both,
       asl_sim_move_wide_both, asl_sim_fmov_w_both]
QED

Theorem asl_sim_scalar_cases = aslEvalLib.pilot_simulation asl_sim_scalar_cases_both
