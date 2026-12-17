Theory aslSimScalarFp
Ancestors aslFpUnpack aslStep aslMemLemmas aslFpControl binary64 arm64Fp arm64Isa
Libs aslEvalLib intLib wordsLib

Triviality fpcr_zero_of_full:
  state_rel s asl ∧ arm64_asl_full asl ⇒ s.fpcr && 0x07FFBF07w = 0w
Proof
  rw[state_rel_def, arm64_asl_full_def] >> gvs[]
QED

Triviality set_sign:
  (((if negative then 1w else 0w):word1) @@ ((62 >< 0) (w:word64):63 word)):word64 =
  f64_with_sign negative w
Proof
  `w2n (w2w (w:word64):63 word) = f64_code w` by
    simp[wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def, f64_code_def] >>
  `((62 >< 0) (w:word64):63 word) = w2w w` by blastLib.BBLAST_TAC >>
  qpat_x_assum `w2n _ = f64_code _` (assume_tac o SYM) >>
  Cases_on `negative` >>
  asm_simp_tac bool_ss [f64_with_sign_def, GSYM wordsTheory.word_add_n2w,
                        GSYM wordsTheory.w2w_def] >>
  blastLib.BBLAST_TAC
QED

Triviality clear_sign:
  (((0w:word1) @@ ((62 >< 0) (w:word64):63 word)):word64) = f64_with_sign F w
Proof
  mp_tac (Q.INST [`negative` |-> `F`] set_sign) >> simp[]
QED

Triviality invert_sign:
  (((¬((63 >< 63) (w:word64):word1)) @@
    ((62 >< 0) w:63 word)):word64) = f64_with_sign (¬f64_sign w) w
Proof
  `((63 >< 63) (w:word64):word1) = if f64_sign w then 1w else 0w` by
    simp[GSYM f64_decode_sign, machine_ieeeTheory.fp64_to_float_def] >>
  Cases_on `f64_sign w` >> gvs[GSYM set_sign] >> blastLib.BBLAST_TAC
QED

Triviality invert_sign_bit:
  (v2w [¬(x:word64) ' 63] : word1) @@
    ((62 >< 0) x : 63 word) = f64_with_sign (¬f64_sign x) x
Proof
  qsuff_tac `(v2w [¬(x:word64) ' 63] : word1) = ¬((63 >< 63) x : word1)`
  >- simp_tac bool_ss [invert_sign] >>
  Cases_on `(x:word64) ' 63` >>
  asm_simp_tac bool_ss [bitstringTheory.v2w_T, bitstringTheory.v2w_F] >>
  pop_assum mp_tac >> blastLib.BBLAST_TAC
QED

Triviality word128_write64_from_zero:
  word_modify (λi. COND (i ≤ 63) ((x:word64) ' i)) (0w:word128) = w2w x
Proof
  srw_tac [fcpLib.FCP_ss, wordsLib.SIZES_ss, numSimps.ARITH_ss]
    [wordsTheory.w2w, wordsTheory.word_modify_def, wordsTheory.word_index,
     DECIDE ``(i:num) ≤ 63 ⇔ i < 64``]
QED

Triviality vreg_write128:
  (w2w (word_modify (λi. COND (i ≤ 127) ((x:word128) ' i))
    (z:2048 word)) : word128) = x
Proof
  srw_tac [fcpLib.FCP_ss, wordsLib.SIZES_ss, numSimps.ARITH_ss]
    [wordsTheory.w2w, wordsTheory.word_modify_def, wordsTheory.word_index]
QED

Triviality low64_word_bits:
  (63 -- 0) (x:word128) = (w2w (w2w x : word64) : word128)
Proof
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_fp_unary_sign:
  opn ≠ Fsqrt ⇒ asl_sim_full (ScalarFpUnary opn d n)
Proof
  Cases_on `opn` >>
  simp_tac bool_ss [TypeBase.distinct_of ``:arm_fp_unary``, asl_sim_full_def] >>
  rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac fpcr_zero_bit >>
  imp_res_tac state_rel_vreg64 >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, fp_unary_base_def, reg_fields_def, insert_field_def,
       execute_with_def, fp_unary_def, fp_result_def, fp_status_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   Cases_on `ARB:bool` >>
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
   gvs (fp_merge64_def :: listTheory.LENGTH_LUPDATE :: aslEvalLib.rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE,
      listTheory.EL_LUPDATE, w2w_write_low64, wordsTheory.w2w_w2w,
      wordsTheory.WORD_ALL_BITS, clear_sign, invert_sign] >>
   fs[Num_ABS_31_w2n] >>
   asm_simp_tac bool_ss [EVAL ``i2w 0 : word128``, word128_write64_from_zero,
                        vreg_write128, low64_word_bits, clear_sign, invert_sign, invert_sign_bit])
QED


Triviality fp_compare_status:
  fpcr && 0x07FFBF07w = 0w ⇒
  fp_status fpcr fpsr (fp_compare 0w signal_all x y) =
    SOME (fpsr || (fp_compare 0w signal_all x y).exceptions)
Proof
  strip_tac >>
  `¬(fp_compare 0w signal_all x y).force_ufc` by
    simp[fp_compare_def, fp_unpack_def, fp_denorm_def, fp_result_def] >>
  simp[fpcr_zero_status, scalar_fp_zero_exception_mask]
QED

Triviality compare_exception_bits:
  (fp_compare 0w signal_all x y).exceptions = 0w ∨
  (fp_compare 0w signal_all x y).exceptions = 1w
Proof
  simp[fp_compare_def, fp_unpack_def, fp_denorm_def, fp_result_def] >>
  rw[]
QED

Triviality fp_status_invalid_mask:
  0x9fw && ((bits:word64) || 1w) = (0x9fw && bits) || 1w
Proof
  blastLib.BBLAST_TAC
QED

val scalar_compare_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPCompare``, ``armv9_p3$FPProcessException``] I
val scalar_compare_step =
  Lib.with_flag (aslEvalLib.exec_compset, scalar_compare_cmp) aslEvalLib.EXEC_STEP_TAC

Theorem asl_sim_fp_compare:
  asl_sim_full (ScalarFpCompare signal_all zero n m)
Proof
  simp_tac bool_ss [asl_sim_full_def] >> rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac state_rel_vreg64 >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`ExecuteA64 _`],
   Cases_on `signal_all` >> Cases_on `zero` >>
   gvs[encode_def, reg_fields_def, insert_field_def,
       flag_field_def, execute_with_def, fp_compare_status, functional_storage_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   qmatch_goalsub_abbrev_tac `FPCompare _ _ _ _ seen` >>
   `HaveAltFP () seen = {(Value F,seen)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `HaveAArch64 () seen = {(Value T,seen)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `(PSTATE_ref.read_from seen.regstate).ProcState_nRW = 0w` by
     (fs[Abbr `seen`, arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def]) >>
   `s.fpcr && 0x07FFBF07w = 0w` by
     (PURE_ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >> first_assum ACCEPT_TAC) >>
   qpat_assum `∀t. (63 >< 0) _ = _` (PURE_REWRITE_TAC o single) >>
   qpat_assum `s.fpcr && _ = 0w` (PURE_REWRITE_TAC o single) >>
   qpat_assum `HaveAltFP () seen = _` (PURE_REWRITE_TAC o single o MATCH_MP fp_compare64) >>
   unabbrev_all_tac >>
   qmatch_goalsub_abbrev_tac `alt.exceptions = (0w:word64)` >>
   `alt.exceptions = 0w ∨ alt.exceptions = 1w` by (simp[Abbr `alt`, compare_exception_bits]) >>
   asm_rewrite_tac[] >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   qpat_assum `HaveAArch64 () _ = _` (fn arch =>
     qpat_assum `(PSTATE_ref.read_from _.regstate).ProcState_nRW = 0w` (fn mode =>
       PURE_REWRITE_TAC [MATCH_MP fp_process_exception_untrapped (CONJ mode arch)])) >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   scalar_compare_step >> scalar_compare_step >> scalar_compare_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   qpat_x_assum `state_rel s asl`
     (strip_assume_tac o SIMP_RULE (srw_ss()) (LET_THM :: aslEvalLib.rel_simps)) >>
   qpat_x_assum `arm64_asl_full asl`
     (strip_assume_tac o SIMP_RULE (srw_ss()) (LET_THM :: aslEvalLib.rel_simps)) >>
   PURE_REWRITE_TAC [state_rel_def, arm64_asl_full_def, arm64_asl_config_def] >>
   PURE_REWRITE_TAC (LET_THM :: aslEvalLib.rel_simps) >>
   rpt conj_tac >>
   asm_simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM, fp_status_invalid_mask])
QED
