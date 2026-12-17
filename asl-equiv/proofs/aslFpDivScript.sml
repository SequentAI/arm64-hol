Theory aslFpDiv
Ancestors aslFpSpecial aslFpBinaryRatio aslFpRatio aslFpStatus aslFpUnpack binary64 arm64Fp
Libs aslEvalLib wordsLib intLib RealField

val simple_monad = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
  pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY, pairTheory.UNCURRY_DEF, LET_THM]

Triviality unpack_fixed:
  HaveAltFP () a = {(Value F,a)} ⇒
  FPUnpack (w:word64) <|FPCRType_bits := 0w|> a =
  {(Value (fp64_asl_type (fp64_to_float w), (fp64_to_float w).Sign,
    fp64_asl_value (fp64_to_float w)),a)}
Proof
  strip_tac >> irule fp_unpack64 >> simp[]
QED

val round_cmp = aslEvalLib.exec_cmp_with [``armv9_p3$FPRound__1``] I
val round_step = Lib.with_flag (aslEvalLib.exec_compset, round_cmp)
  aslEvalLib.EXEC_LHS_STEP_TAC

Triviality fpround_nearest:
  (FPRound x <|FPCRType_bits := 0w|> 64 a :
    (word64,exception) state_result # regstate sequential_state -> bool) =
  FPRound__1 x <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a
Proof
  round_step >> round_step >> round_step >> round_step >> REFL_TAC
QED

Triviality xor_sign:
  (xor_vec (fp64_to_float x).Sign (fp64_to_float y).Sign : word1) = 1w ⇔
    f64_sign x ≠ f64_sign y
Proof
  Cases_on `f64_sign x` >> Cases_on `f64_sign y` >>
  asm_simp_tac bool_ss [f64_decode_sign] >> EVAL_TAC
QED

val div_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPUnpack``, ``armv9_p3$FPProcessNaNs__1``, ``armv9_p3$HaveAltFP``,
   ``armv9_p3$FPRound``, ``armv9_p3$FPProcessException``, ``armv9_p3$FPProcessDenorms``,
   ``armv9_p3$FPZero``, ``armv9_p3$FPInfinity``, ``armv9_p3$FPDefaultNaN__1``] I
val div_step = Lib.with_flag (aslEvalLib.exec_compset, div_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Theorem fp_div64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPDiv (x:word64) y <|FPCRType_bits := 0w|> a =
  {(Value (fp_binary 0w Fdiv x y).value, fpsr_sticky (fp_binary 0w Fdiv x y).exceptions a)}
Proof
  strip_tac >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss [unpack_fixed] >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss [unpack_fixed, process_nans64] >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss
    ([type_zero, type_inf, GSYM f64_decode_classification, process_nans64, fp_binary_def, fp_denorm_def, fp_unpack_def,
      LET_THM, wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES,
      pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, combinTheory.K_THM,
      TypeBase.case_def_of ``:arm_fp_binary``] @ type_rws ``:word64 arm_fp_result``) >>
  Cases_on `f64_is_nan x ∨ f64_is_nan y` >>
  asm_simp_tac bool_ss ([fpsr_sticky_zero, wordsTheory.WORD_OR_CLAUSES, combinTheory.K_THM,
    wordsTheory.word_len_def, EVAL ``dimindex(:64)``] @ simple_monad @ type_rws ``:word64 arm_fp_result``) >>
  simp_tac bool_ss [fp_div_values_def, LET_THM] >>
  Cases_on `f64_is_inf x ∧ f64_is_inf y ∨ f64_is_zero x ∧ f64_is_zero y`
  >- (asm_simp_tac bool_ss [fp_result_def] >>
      simp_tac bool_ss (combinTheory.K_THM :: type_rws ``:word64 arm_fp_result``) >>
      `FPDefaultNaN__1 <|FPCRType_bits := 0w|> 64 a = {(Value (fp_default_nan 0w),a)}`
        by (irule default_nan64 >> asm_rewrite_tac[]) >>
      asm_simp_tac bool_ss simple_monad >>
      asm_simp_tac bool_ss
        ([fp_exception_sticky, TypeBase.case_def_of ``:FPExc``, denorm_sticky, altfp_sticky] @ simple_monad) >>
      Cases_on `f64_is_zero y` >>
      asm_simp_tac bool_ss ([denorm_sticky, altfp_sticky] @ simple_monad)) >>
  Cases_on `f64_is_inf x ∨ f64_is_zero y`
  >- (Cases_on `f64_is_inf x` >> Cases_on `f64_is_zero y` >>
      asm_simp_tac bool_ss ([fp_result_def, fpzero_infinity64, xor_sign,
        fp_exception_sticky, TypeBase.case_def_of ``:FPExc``, denorm_sticky, altfp_sticky,
        fpsr_sticky_zero, combinTheory.K_THM] @ simple_monad @ type_rws ``:word64 arm_fp_result``) >>
      REFL_TAC) >>
  Cases_on `f64_is_zero x ∨ f64_is_inf y`
  >- (fs[DE_MORGAN_THM] >>
      asm_simp_tac bool_ss ([fp_result_def, fpzero_infinity64, xor_sign,
        denorm_sticky, fpsr_sticky_zero, combinTheory.K_THM] @ simple_monad @
        type_rws ``:word64 arm_fp_result``)) >>
  full_simp_tac bool_ss [DE_MORGAN_THM] >>
  `f64_is_finite x ∧ f64_is_finite y` by simp[finite_from_tags] >>
  `float_is_finite (fp64_to_float x) ∧ float_is_finite (fp64_to_float y)` by
    asm_rewrite_tac[GSYM f64_decode_classification] >>
  asm_simp_tac bool_ss [fp64_asl_value_def, binary_ieeeTheory.float_is_finite_float_value,
    TypeBase.case_def_of ``:float_value``, fpround_nearest, fp_rounding_def, wordsTheory.word_bit_0] >>
  qabbrev_tac `value = float_to_real (fp64_to_float x) / float_to_real (fp64_to_float y)` >>
  qabbrev_tac `numerator = f64_units x * 2 ** 1074` >>
  qabbrev_tac `denominator = f64_units y` >>
  qabbrev_tac `negative = (f64_sign x ≠ f64_sign y)` >>
  qabbrev_tac `result = fp_arith_round 0w numerator denominator
    (f64_round_flags roundTiesToEven negative numerator denominator)` >>
  `0 < f64_units x ∧ 0 < f64_units y` by
    metis_tac[finite_units_nonzero] >>
  `0 < numerator ∧ 0 < denominator` by
    simp[Abbr `numerator`, Abbr `denominator`] >>
  `value = (if negative then -(&numerator / (&denominator * 2r pow 1074))
             else &numerator / (&denominator * 2r pow 1074))` by
    asm_simp_tac bool_ss [Abbr `value`, Abbr `negative`, Abbr `numerator`,
      Abbr `denominator`, binary64_div_real] >>
  mp_tac (Q.INST [`n` |-> `numerator`, `d` |-> `denominator`,
       `v` |-> `value`] fp_round_ratio64) >>
  impl_tac
  >- asm_simp_tac bool_ss [Abbr `result`] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  asm_simp_tac bool_ss ([denorm_sticky, altfp_sticky] @ simple_monad)
QED

Theorem fp_mul64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPMul (x:word64) y <|FPCRType_bits := 0w|> a =
  {(Value (fp_binary 0w Fmul x y).value, fpsr_sticky (fp_binary 0w Fmul x y).exceptions a)}
Proof
  strip_tac >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss [unpack_fixed] >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss [unpack_fixed, process_nans64] >>
  div_step >> div_step >> div_step >> div_step >>
  asm_simp_tac bool_ss
    ([type_zero, type_inf, GSYM f64_decode_classification, process_nans64, fp_binary_def, fp_denorm_def, fp_unpack_def,
      LET_THM, wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES,
      pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, combinTheory.K_THM,
      TypeBase.case_def_of ``:arm_fp_binary``] @ type_rws ``:word64 arm_fp_result``) >>
  Cases_on `f64_is_nan x ∨ f64_is_nan y` >>
  asm_simp_tac bool_ss ([fpsr_sticky_zero, wordsTheory.WORD_OR_CLAUSES, combinTheory.K_THM,
    wordsTheory.word_len_def, EVAL ``dimindex(:64)``] @ simple_monad @ type_rws ``:word64 arm_fp_result``) >>
  `∀w. ¬(f64_is_inf w ∧ f64_is_zero w)` by simp[f64_is_inf_def, f64_is_zero_def] >>
  `(f64_is_inf x ∨ f64_is_inf y) ∧ (f64_is_zero x ∨ f64_is_zero y) ⇔
    f64_is_inf x ∧ f64_is_zero y ∨ f64_is_zero x ∧ f64_is_inf y` by metis_tac[] >>
  asm_simp_tac bool_ss [fp_mul_values_def, LET_THM] >>
  Cases_on `f64_is_inf x ∧ f64_is_zero y ∨ f64_is_zero x ∧ f64_is_inf y`
  >- (asm_simp_tac bool_ss [fp_result_def] >>
      simp_tac bool_ss (combinTheory.K_THM :: type_rws ``:word64 arm_fp_result``) >>
      `FPDefaultNaN__1 <|FPCRType_bits := 0w|> 64 a = {(Value (fp_default_nan 0w),a)}`
        by (irule default_nan64 >> asm_rewrite_tac[]) >>
      asm_simp_tac bool_ss simple_monad >>
      asm_simp_tac bool_ss
        ([fp_exception_sticky, TypeBase.case_def_of ``:FPExc``, denorm_sticky, altfp_sticky] @ simple_monad)) >>
  Cases_on `f64_is_inf x ∨ f64_is_inf y`
  >- (asm_simp_tac bool_ss ([fp_result_def, fpzero_infinity64, xor_sign,
        denorm_sticky, fpsr_sticky_zero, combinTheory.K_THM] @ simple_monad @
        type_rws ``:word64 arm_fp_result``) >>
      Cases_on `f64_is_zero x` >> Cases_on `f64_is_zero y` >>
      fs[DE_MORGAN_THM] >> metis_tac[]) >>
  Cases_on `f64_is_zero x ∨ f64_is_zero y`
  >- (fs[DE_MORGAN_THM] >>
      asm_simp_tac bool_ss ([fp_result_def, fpzero_infinity64, xor_sign,
        denorm_sticky, fpsr_sticky_zero, combinTheory.K_THM] @ simple_monad @
        type_rws ``:word64 arm_fp_result``)) >>
  full_simp_tac bool_ss [DE_MORGAN_THM] >>
  `f64_is_finite x ∧ f64_is_finite y` by simp[finite_from_tags] >>
  `float_is_finite (fp64_to_float x) ∧ float_is_finite (fp64_to_float y)` by
    asm_rewrite_tac[GSYM f64_decode_classification] >>
  asm_simp_tac bool_ss [fp64_asl_value_def, binary_ieeeTheory.float_is_finite_float_value,
    TypeBase.case_def_of ``:float_value``, fpround_nearest, fp_rounding_def, wordsTheory.word_bit_0] >>
  qabbrev_tac `value = float_to_real (fp64_to_float x) * float_to_real (fp64_to_float y)` >>
  qabbrev_tac `numerator = f64_units x * f64_units y` >>
  qabbrev_tac `denominator:num = 2 ** 1074` >>
  qabbrev_tac `negative = (f64_sign x ≠ f64_sign y)` >>
  qabbrev_tac `result = fp_arith_round 0w numerator denominator
    (f64_round_flags roundTiesToEven negative numerator denominator)` >>
  `0 < f64_units x ∧ 0 < f64_units y` by
    metis_tac[finite_units_nonzero] >>
  `0 < numerator ∧ 0 < denominator` by
    simp[Abbr `numerator`, Abbr `denominator`] >>
  `value = (if negative then -(&numerator / (&denominator * 2r pow 1074))
             else &numerator / (&denominator * 2r pow 1074))` by
    asm_simp_tac bool_ss [Abbr `value`, Abbr `negative`, Abbr `numerator`,
      Abbr `denominator`, binary64_mul_real] >>
  mp_tac (Q.INST [`n` |-> `numerator`, `d` |-> `denominator`,
       `v` |-> `value`] fp_round_ratio64) >>
  impl_tac
  >- asm_simp_tac bool_ss [Abbr `result`] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  asm_simp_tac bool_ss ([denorm_sticky, altfp_sticky] @ simple_monad)
QED
