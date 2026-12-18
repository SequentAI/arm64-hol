Theory aslFpSpecial
Ancestors aslFpUnpack aslFpControl aslFpStatus binary64 binary64Arith arm64Fp
Libs aslEvalLib wordsLib intLib

val special_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPProcessException``, ``armv9_p3$FPProcessNaN__1``,
   ``armv9_p3$HaveAltFP``, ``armv9_p1$HaveAArch64``] I
val special_step = Lib.with_flag (aslEvalLib.exec_compset, special_cmp)
    aslEvalLib.EXEC_LHS_STEP_TAC

Theorem process_nan64:
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  FPProcessNaN__1 (if signaling then FPType_SNaN else FPType_QNaN)
    (x:word64) <|FPCRType_bits := 0w|> T a =
  {(Value (if signaling then x || 0x8000000000000w else x),
    fpsr_sticky (if signaling then 1w else 0w) a)}
Proof
  strip_tac >> Cases_on `signaling` >> asm_rewrite_tac[] >>
  PURE_ONCE_REWRITE_TAC [armv9_p3Theory.FPProcessNaN__1_def] >>
  special_step >> special_step >> special_step >> special_step >>
  special_step >> special_step >> special_step >> special_step >>
  asm_simp_tac bool_ss [fp_exception_sticky, TypeBase.case_def_of ``:FPExc``, fpsr_sticky_zero] >>
  special_step >> special_step >> special_step >> special_step >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  simp[] >> blastLib.BBLAST_TAC
QED

Triviality type_snan:
  fp64_asl_type fp = FPType_SNaN ⇔ float_is_signalling fp
Proof
  simp[fp64_asl_type_def] >> rpt (COND_CASES_TAC >> simp[])
QED

Triviality type_qnan:
  fp64_asl_type fp = FPType_QNaN ⇔ float_is_nan fp ∧ ¬float_is_signalling fp
Proof
  simp[fp64_asl_type_def] >> rpt (COND_CASES_TAC >> simp[])
QED

Theorem signalling_sets_quiet_bit:
  ¬float_is_signalling (fp64_to_float x) ∧ float_is_nan (fp64_to_float x) ⇒
    x || 0x8000000000000w = x
Proof
  simp[binary_ieeeTheory.float_is_signalling_def, machine_ieeeTheory.fp64_to_float_def] >>
  strip_tac >> qpat_x_assum `word_msb _` mp_tac >>
  simp_tac bool_ss [wordsTheory.word_msb_def] >> blastLib.BBLAST_TAC
QED

Theorem process_nans64:
  HaveAltFP () a = {(Value F,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  FPProcessNaNs__1 (fp64_asl_type (fp64_to_float x))
    (fp64_asl_type (fp64_to_float y)) (x:word64) (y:word64) <|FPCRType_bits := 0w|> T a =
  (if f64_is_nan x ∨ f64_is_nan y then
     {(Value (T,(fp_nan_result 0w x y).value),
        fpsr_sticky (fp_nan_result 0w x y).exceptions a)}
   else {(Value (F,0w),a)})
Proof
  strip_tac >>
  special_step >> special_step >> special_step >> special_step >>
  special_step >> special_step >> special_step >> special_step >>
  PURE_REWRITE_TAC [type_snan, type_qnan, f64_decode_classification] >>
  Cases_on `float_is_signalling (fp64_to_float x)` >>
  Cases_on `float_is_signalling (fp64_to_float y)` >>
  Cases_on `float_is_nan (fp64_to_float x)` >>
  Cases_on `float_is_nan (fp64_to_float y)` >>
  fs[binary_ieeeTheory.float_is_signalling_def] >>
  asm_simp_tac (srw_ss())
    [fp64_asl_type_def, binary_ieeeTheory.float_is_signalling_def,
     fp_nan_result_def, binary64ArithTheory.f64_is_signalling_def,
     f64_decode_classification, wordsTheory.word_bit_0, fp_result_def] >>
  special_step >> special_step >> special_step >>
  asm_simp_tac bool_ss
    (map (fn b => SIMP_RULE bool_ss [] (Q.INST [`signaling` |-> b] process_nan64)) [`T`, `F`] @
     [fpsr_sticky_zero, LET_THM]) >>
  special_step >> special_step >> special_step >>
  asm_simp_tac (srw_ss()) [fpsr_sticky_zero, signalling_sets_quiet_bit,
    binary_ieeeTheory.float_is_signalling_def, LET_THM]
QED

Theorem denorm_sticky:
  HaveAltFP () a = {(Value F,a)} ⇒
  FPProcessDenorm t n <|FPCRType_bits := 0w|> a = {(Value (),a)} ∧
  FPProcessDenorms t u n <|FPCRType_bits := 0w|> a = {(Value (),a)}
Proof
  simp[sail2_concurrency_interfaceTheory.bind_def, armv9_p3Theory.FPProcessDenorm_def,
       armv9_p3Theory.FPProcessDenorms_def, sail2_monadic_combinatorsTheory.and_boolM_def] >>
  strip_tac >>
  gvs[sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
      sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def]
QED

Theorem altfp_sticky:
  HaveAltFP () a = {(Value F,a)} ⇒
  HaveAltFP () (fpsr_sticky mask a) = {(Value F,fpsr_sticky mask a)}
Proof
  simp[armv9_p3Theory.HaveAltFP_def, armv9_p1Theory.IsFeatureImplemented_def,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
    sail2_state_monadTheory.readS_def, sail2_state_monadTheory.read_regS_def,
    sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.state_result_case_def,
    pairTheory.pair_case_def, fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def,
    armv9_typesTheory.FeatureImpl_ref_def]
QED

Theorem type_zero:
  fp64_asl_type fp = FPType_Zero ⇔ float_is_zero fp
Proof
  Cases_on `fp.Exponent = -1w` >> Cases_on `fp.Exponent = 0w` >>
  Cases_on `fp.Significand = 0w` >>
  fs[fp64_asl_type_def, binary_ieeeTheory.float_is_signalling_def,
    binary_ieeeTheory.float_is_nan_def, binary_ieeeTheory.float_is_infinite_def,
    binary_ieeeTheory.float_value_def, binary_ieeeTheory.float_is_zero] >>
  rpt (COND_CASES_TAC >> fs[])
QED

Theorem type_inf:
  fp64_asl_type fp = FPType_Infinity ⇔ float_is_infinite fp
Proof
  Cases_on `fp.Exponent = -1w` >> Cases_on `fp.Significand = 0w` >>
  fs[fp64_asl_type_def, binary_ieeeTheory.float_is_signalling_def,
    binary_ieeeTheory.float_is_nan_def, binary_ieeeTheory.float_is_infinite_def,
    binary_ieeeTheory.float_value_def] >>
  rpt (COND_CASES_TAC >> fs[])
QED

val simple_monad = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
  pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY]

Theorem fpzero_infinity64:
  (FPZero sign 64 a = {(Value (f64_with_sign (sign = 1w) 0w :word64),a)}) ∧
  (FPInfinity sign 64 a = {(Value (f64_with_sign (sign = 1w) f64_inf),a)})
Proof
  `sign = 0w ∨ sign = 1w` by blastLib.BBLAST_TAC >>
  pop_assum strip_assume_tac >> asm_rewrite_tac[] >> conj_tac >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> EVAL_TAC
QED

val nan_cmp = aslEvalLib.exec_cmp_with [``armv9_p3$HaveAltFP``] I
val nan_step = Lib.with_flag (aslEvalLib.exec_compset, nan_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Theorem default_nan64:
  HaveAltFP () a = {(Value F,a)} ⇒
  FPDefaultNaN__1 <|FPCRType_bits := 0w|> 64 a = {(Value (fp_default_nan 0w),a)}
Proof
  strip_tac >>
  nan_step >> nan_step >> nan_step >> nan_step >>
  asm_simp_tac bool_ss simple_monad >>
  nan_step >> nan_step >> nan_step >> nan_step >>
  EVAL_TAC
QED

Theorem finite_from_tags:
  ¬f64_is_nan w ∧ ¬f64_is_inf w ⇒ f64_is_finite w
Proof
  Cases_on `float_value (fp64_to_float w)` >>
  fs[f64_decode_classification, binary_ieeeTheory.float_is_finite_def,
    binary_ieeeTheory.float_is_nan_def, binary_ieeeTheory.float_is_infinite_def]
QED

Theorem fp64_rebuild_signed:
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
