(* The Armv9.4-A simulation of scalar instructions. *)
Theory aslSimScalar
Ancestors aslStep arm64Isa
Libs aslEvalLib

Theorem page_mask[local]:
  (pc : word64) && ¬i2w 4095 = 0xFFFFFFFFFFFFF000w && pc
Proof
  REWRITE_TAC[integer_wordTheory.i2w_pos] >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_pc_address[local]:
  asl_sim (PcAddress page d imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `page` >> Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs aslEvalLib.rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >> fs[page_mask] >>
   CONV_TAC (TRY_CONV (LHS_CONV (REWR_CONV wordsTheory.WORD_ADD_COMM))) >>
   blastLib.BBLAST_TAC)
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

Theorem asl_sim_fmov_w[local]:
  asl_sim (SimdTransfer FmovW d n)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, simd_transfer_base_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg32 >>
   gvs (simd_extract_def :: aslEvalLib.rel_simps))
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

Theorem asl_sim_branch_imm[local]:
  asl_sim (BranchImm link imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `link` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   split_guard_tac tbi_guard >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (branch_def :: aslEvalLib.rel_simps) >>
   simp[toString_30, EVAL ``i2w 4 : word64``] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_branch_reg[local]:
  i = Br n ∨ i = Blr n ∨ i = Ret n ⇒ asl_sim i
Proof
  rw[] >> rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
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
   split_guard_tac tbi_guard >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: aslEvalLib.rel_simps) >>
   simp[toString_30, EVAL ``i2w 4 : word64``])
QED

Theorem asl_sim_bcond[local]:
  asl_sim (BCond cond imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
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
   split_guard_tac tbi_guard >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (branch_def :: aslEvalLib.rel_simps) >>
   blastLib.BBLAST_TAC)
QED

(* Simplification can choose the witness once execution gives a singleton. *)
fun while_simulating tac (asms, goal) =
  if is_exists goal then tac (asms, goal) else ALL_TAC (asms, goal)

val exec_sim_tac = while_simulating aslEvalLib.EXEC_STEP_TAC
val choose_sim_result_tac = while_simulating (irule_at (Pos hd) EQ_REFL)

Theorem asl_sim_compare_branch[local]:
  asl_sim (CompareBranch sf nz t imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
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
    choose_sim_result_tac >>
    gvs (branch_def :: aslEvalLib.rel_simps) >>
    blastLib.BBLAST_TAC))
QED

Theorem asl_sim_add_carry[local]:
  asl_sim (AddCarry sf sub flags d n m)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `flags` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (write_arith_def :: arm_add_with_carry_def :: gpr_def :: word1_flag ::
        EVAL ``(-1w : word64)`` :: EVAL ``(-1w : word32)`` ::
        aslEvalLib.rel_simps))
QED

(* Fixed fields stay constant even when an overlapping word is symbolic. *)
fun literal_field_conv t =
  let
    val (hi, lo, w, _) = wordsSyntax.dest_word_extract t
    val _ = if type_of w = ``:word32`` andalso
               numSyntax.is_numeral hi andalso numSyntax.is_numeral lo
            then () else raise UNCHANGED
    fun zero v = v |-> wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dest_word_type (type_of v))
    val w' = rhs (concl (EVAL (subst (map zero (free_vars t)) t)))
    val _ = if wordsSyntax.is_word_literal w' then () else raise UNCHANGED
  in
    blastLib.BBLAST_PROVE (mk_eq (t, w'))
    handle HolSatLib.SAT_cex _ => raise UNCHANGED
  end

Theorem move_wide_positions[local] =
  LIST_CONJ (map EVAL
    [``w2n (((0w : word2) @@ (0w : word4)) : word6)``,
     ``w2n (((1w : word2) @@ (0w : word4)) : word6)``,
     ``w2n (((2w : word2) @@ (0w : word4)) : word6)``,
     ``w2n (((3w : word2) @@ (0w : word4)) : word6)``])

Theorem move_wide_insert[local]:
  update_subrange_vec_dec (x : word64) 15 0 (imm : word16) =
    (x && ¬0xffffw) || w2w imm ∧
  update_subrange_vec_dec x 31 16 imm =
    (x && ¬(0xffffw << 16)) || (w2w imm << 16) ∧
  update_subrange_vec_dec x 47 32 imm =
    (x && ¬(0xffffw << 32)) || (w2w imm << 32) ∧
  update_subrange_vec_dec x 63 48 imm =
    (x && ¬(0xffffw << 48)) || (w2w imm << 48) ∧
  update_subrange_vec_dec (y : word32) 15 0 imm =
    (y && ¬0xffffw) || w2w imm ∧
  update_subrange_vec_dec y 31 16 imm =
    (y && ¬(0xffffw << 16)) || (w2w imm << 16)
Proof
  rewrite_tac[sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
              sail2_valuesTheory.nat_of_int_def] >>
  simp[] >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_move_wide[local]:
  asl_sim (MoveWide sf opc hw d imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `hw` >> Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def,
       wordsTheory.word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC DEPTH_CONV literal_field_conv) >>
   REWRITE_TAC[move_wide_positions,
               EVAL ``(16 : int) + 15``, EVAL ``(32 : int) + 15``,
               EVAL ``(48 : int) + 15``, integerTheory.INT_ADD_LID,
               move_wide_insert] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >> blastLib.BBLAST_TAC)
QED

Theorem asl_sim_test_branch[local]:
  asl_sim (TestBranch nz bit t imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  wordsLib.Cases_on_word_value `bit` >> Cases_on `nz` >>
  Cases_on `t = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def,
       gpr_def, functional_storage_def, wordsTheory.word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC DEPTH_CONV literal_field_conv) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC DEPTH_CONV literal_field_conv) >>
   ASM_SIMP_TAC bool_ss [low_word32, word1_flag] >>
   split_guard_tac ``(x : α word) ' k`` >>
   ASM_REWRITE_TAC [] >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   split_guard_tac tbi_guard >>
   ASM_REWRITE_TAC [] >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   exec_sim_tac >> exec_sim_tac >> exec_sim_tac >>
   choose_sim_result_tac >>
   gvs (branch_def :: word1_flag :: wordsTheory.word_bit_def ::
        wordsTheory.WORD_ALL_BITS :: wordsTheory.w2w :: aslEvalLib.rel_simps) >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_scalar_cases:
  asl_sim (Br r) ∧ asl_sim (Blr r) ∧ asl_sim (Ret r) ∧
  asl_sim (BranchImm link disp) ∧ asl_sim (BCond cond off) ∧
  asl_sim (CompareBranch sf nz t bdisp) ∧ asl_sim (TestBranch nz bit t tdisp) ∧
  asl_sim (PcAddress page d imm) ∧
  asl_sim (AddCarry sf sub flags d n m) ∧
  asl_sim (MoveWide sf opc hw d wimm) ∧
  asl_sim (SimdTransfer FmovW d n)
Proof
  simp[asl_sim_branch_reg, asl_sim_branch_imm, asl_sim_bcond,
       asl_sim_compare_branch, asl_sim_test_branch, asl_sim_pc_address, asl_sim_add_carry,
       asl_sim_move_wide, asl_sim_fmov_w]
QED
