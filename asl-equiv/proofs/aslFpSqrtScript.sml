Theory aslFpSqrt
Ancestors aslFpRound aslFpSpecial aslFpStatus aslFpUnpack binary64 binary64Arith arm64Fp armv9_p4
Libs aslEvalLib intLib wordsLib RealField

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Triviality sqrt_rounding:
  f64_is_finite w ∧ ¬f64_is_zero w ∧ ¬f64_sign w ∧
  f64_sqrt_positive roundTiesToEven w = (ieee,result) ⇒
  0 < sqrt (float_to_real (fp64_to_float w)) ∧
  (float_round_with_flags roundTiesToEven F (sqrt (float_to_real (fp64_to_float w))) :
     flags # (52,11) float) = (ieee,fp64_to_float result) ∧
  ¬ieee.Underflow_BeforeRounding
Proof
  strip_tac >>
  `0 < float_to_real (fp64_to_float w)` by
    (imp_res_tac f64_value_units >>
     `0 < f64_units w` by
       (simp[f64_units_def] >>
        `0 < f64_code w ∧ f64_code w < 0x7ff0000000000000` by
          (gvs[f64_is_zero_def, f64_is_finite_def, f64_exp_def, arithmeticTheory.DIV_LT_X] >>
           decide_tac) >>
        metis_tac[f64_magnitude_endpoints, f64_magnitude_strict_mono,
                   arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
     `float_is_finite (fp64_to_float w)` by asm_rewrite_tac[GSYM f64_decode_classification] >>
     qpat_x_assum `float_value _ = Float _` mp_tac >>
     asm_simp_tac bool_ss [binary_ieeeTheory.float_is_finite_float_value,
       TypeBase.one_one_of ``:float_value``] >>
     disch_then SUBST1_TAC >>
     asm_simp_tac (srw_ss()) [f64_signed_units_def, intrealTheory.real_of_int_num,
       realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]) >>
  conj_tac >- simp[realTheory.SQRT_POS_LT] >>
  conj_tac
  >- (irule EQ_SYM >>
      mp_tac (Q.INST [`m` |-> `roundTiesToEven`] f64_sqrt_positive_correct) >>
      `float_is_finite (fp64_to_float w)` by asm_rewrite_tac[GSYM f64_decode_classification] >>
      asm_simp_tac bool_ss [pairTheory.PAIR_MAP, pairTheory.FST, pairTheory.SND,
        combinTheory.I_THM, binary_ieeeTheory.float_sqrt_def, f64_decode_classification,
        f64_decode_sign, binary_ieeeTheory.float_is_finite_float_value,
        pairTheory.pair_case_def, pairTheory.UNCURRY_DEF,
        TypeBase.case_def_of ``:float_value``, GSYM realTheory.REAL_NOT_LT]) >>
  qpat_x_assum `f64_sqrt_positive _ _ = _`
    (mp_tac o AP_TERM ``λp:flags # word64. (FST p).Underflow_BeforeRounding``) >>
  simp_tac bool_ss ([f64_sqrt_positive_def, LET_THM, binary_ieeeTheory.clear_flags_def,
    pairTheory.FST, combinTheory.K_THM] @ type_rws ``:flags``)
QED

Triviality type_nan:
  fp64_asl_type fp = FPType_SNaN ∨ fp64_asl_type fp = FPType_QNaN ⇔ float_is_nan fp
Proof
  simp[fp64_asl_type_def, binary_ieeeTheory.float_is_signalling_def] >>
  rpt (COND_CASES_TAC >> fs[])
QED

val simple_monad = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
  pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY]

val sqrt_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPUnpack``, ``armv9_p3$FPProcessNaN__1``, ``armv9_p3$FPProcessDenorm``,
   ``armv9_p3$FPDefaultNaN__1``, ``armv9_p3$FPRound__1``, ``armv9_p3$FPRound__2``, ``armv9_p3$FPProcessException``] I
val sqrt_step = Lib.with_flag (aslEvalLib.exec_compset, sqrt_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Triviality fp64_rebuild_signed:
  w = f64_with_sign (f64_sign w) (n2w (f64_code w))
Proof
  simp[f64_with_sign_def, f64_code_def, f64_sign_def, wordsTheory.dimword_def,
    arithmeticTheory.MOD_MULT_MOD] >>
  `w2n (w:word64) < 0x10000000000000000` by
    (ONCE_REWRITE_TAC [GSYM (EVAL ``dimword(:64)``)] >>
     ACCEPT_TAC (Q.ISPEC `w:word64` wordsTheory.w2n_lt)) >>
  `w2n w MOD 0x8000000000000000 < 0x8000000000000000` by simp[arithmeticTheory.MOD_LESS] >>
  `w2n w MOD 0x8000000000000000 < 0x10000000000000000` by decide_tac >>
  asm_simp_tac bool_ss [arithmeticTheory.LESS_MOD, arithmeticTheory.MOD_MOD] >>
  Cases_on `w2n w < 0x8000000000000000`
  >- fs[arithmeticTheory.LESS_MOD, wordsTheory.n2w_w2n] >>
  `w2n w MOD 0x8000000000000000 = w2n w - 0x8000000000000000` by
    (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
  `w2n w MOD 0x8000000000000000 + 0x8000000000000000 = w2n w` by decide_tac >>
  `0x8000000000000000 ≤ w2n w` by decide_tac >>
  asm_simp_tac bool_ss [arithmeticTheory.SUB_ADD, wordsTheory.n2w_w2n]
QED

Triviality single_nan64:
  f64_is_nan w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  FPProcessNaN (fp64_asl_type (fp64_to_float w)) (w:word64) <|FPCRType_bits := 0w|> a =
  {(Value (fp_nan_result 0w w w).value, fpsr_sticky (fp_nan_result 0w w w).exceptions a)}
Proof
  strip_tac >>
  `float_is_nan (fp64_to_float w)` by asm_rewrite_tac[GSYM f64_decode_classification] >>
  `fp64_asl_type (fp64_to_float w) =
    if float_is_signalling (fp64_to_float w) then FPType_SNaN else FPType_QNaN` by
      asm_simp_tac bool_ss [fp64_asl_type_def] >>
  PURE_REWRITE_TAC [armv9_p3Theory.FPProcessNaN_def] >>
  asm_simp_tac bool_ss [process_nan64, fp_nan_result_def, LET_THM, fp_result_def,
    wordsTheory.word_bit_0, binary64ArithTheory.f64_is_signalling_def] >>
  Cases_on `float_is_signalling (fp64_to_float w)` >>
  asm_simp_tac (srw_ss()) [aslFpSpecialTheory.signalling_sets_quiet_bit]
QED

Theorem fp_sqrt64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPSqrt (w:word64) <|FPCRType_bits := 0w|> a =
  {(Value (fp_sqrt 0w w).value, fpsr_sticky (fp_sqrt 0w w).exceptions a)}
Proof
  strip_tac >>
  sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
  sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
  qpat_assum `HaveAltFP () a = _` (fn alt =>
    PURE_REWRITE_TAC [MATCH_MP fp_unpack64 (CONJ alt (REFL ``fp64_to_float w``))]) >>
  sqrt_step >> sqrt_step >> sqrt_step >>
  asm_simp_tac bool_ss [fp_sqrt_def, fp_unpack_def, fp_denorm_def, LET_THM,
    wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES, pairTheory.UNCURRY_DEF,
    pairTheory.pair_case_def, wordsTheory.word_len_def, EVAL ``dimindex(:64)``,
    type_zero, type_inf, type_nan, GSYM f64_decode_classification] >>
  simp_tac bool_ss (combinTheory.K_THM :: type_rws ``:word64 arm_fp_result``) >>
  Cases_on `f64_is_nan w` >- asm_simp_tac bool_ss [single_nan64] >>
  Cases_on `f64_is_zero w`
  >- (asm_simp_tac (srw_ss()) [f64_decode_sign, fpzero_infinity64, fp_result_def,
         fpsr_sticky_zero] >>
      `f64_code w = 0` by fs[f64_is_zero_def] >>
      mp_tac (Q.INST [`w` |-> `w`] fp64_rebuild_signed) >>
      Cases_on `f64_sign w` >> asm_simp_tac bool_ss [EQ_SYM_EQ, EVAL ``(0w:word1) = 1w``]) >>
  Cases_on `f64_sign w`
  >- (asm_simp_tac (srw_ss()) (fp_result_def :: f64_decode_sign :: simple_monad) >>
      `FPDefaultNaN__1 <|FPCRType_bits := 0w|> 64 a = {(Value (fp_default_nan 0w),a)}`
        by (irule default_nan64 >> asm_rewrite_tac[]) >>
      asm_simp_tac bool_ss (fp_exception_sticky :: TypeBase.case_def_of ``:FPExc`` ::
        pairTheory.UNCURRY_DEF :: simple_monad)) >>
  Cases_on `f64_is_inf w`
  >- (asm_simp_tac (srw_ss()) [fp_result_def, f64_decode_sign,
       fpzero_infinity64, fpsr_sticky_zero] >>
      `f64_code w = 0x7ff0000000000000` by fs[f64_is_inf_def] >>
      mp_tac (Q.INST [`w` |-> `w`] fp64_rebuild_signed) >>
      asm_simp_tac bool_ss [f64_inf_def, EQ_SYM_EQ, EVAL ``(0w:word1) = 1w``]) >>
  `f64_is_finite w` by simp[finite_from_tags] >>
  `float_is_finite (fp64_to_float w)` by fs[GSYM f64_decode_classification] >>
  namedCases_on `f64_sqrt_positive roundTiesToEven w` ["ieee value"] >>
  drule_all_then strip_assume_tac sqrt_rounding >>
  `¬(sqrt (float_to_real (fp64_to_float w)) < 0) ∧
    sqrt (float_to_real (fp64_to_float w)) ≠ 0` by RealField.REAL_ASM_ARITH_TAC >>
  asm_simp_tac bool_ss [fp64_asl_value_def, binary_ieeeTheory.float_is_finite_float_value,
    TypeBase.case_def_of ``:float_value``, f64_decode_sign, fp_rounding_def,
    wordsTheory.word_bit_0, pairTheory.pair_case_def, pairTheory.UNCURRY_DEF] >>
  sqrt_step >> sqrt_step >> sqrt_step >>
  `(FPRound__1 (sqrt (float_to_real (fp64_to_float w))) <|FPCRType_bits := 0w|>
      FPRounding_TIEEVEN 64 a : (word64,exception) state_result # regstate sequential_state -> bool) =
     {(Value value,fpsr_sticky (fp_round_exceptions ieee) a)}` by
    (mp_tac (Q.INST [`x` |-> `sqrt (float_to_real (fp64_to_float w))`,
       `fp` |-> `fp64_to_float value`] fp_round64_nearest) >>
     asm_simp_tac bool_ss [fp_round_exceptions_def, wordsTheory.WORD_OR_CLAUSES,
       machine_ieeeTheory.float_to_fp64_fp64_to_float]) >>
  asm_simp_tac (srw_ss()) ([denorm_sticky, altfp_sticky, fp_result_def,
    fp_round_exceptions_def, wordsTheory.WORD_OR_CLAUSES,
    machine_ieeeTheory.float_to_fp64_fp64_to_float] @ simple_monad)
QED
