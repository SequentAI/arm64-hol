Theory aslFpControl
Ancestors arm64Fp armv9_p1 armv9_p3 bitstring
Libs blastLib wordsLib stringLib intLib

Theorem fpcr_zero_bit:
  fpcr && 0x07FFBF07w = 0w ⇒
  ¬word_bit 0 fpcr ∧ ¬word_bit 1 fpcr ∧ ¬word_bit 2 fpcr ∧
  ¬word_bit 11 fpcr ∧ ¬word_bit 22 fpcr ∧ ¬word_bit 23 fpcr ∧
  ¬word_bit 24 fpcr ∧ ¬word_bit 25 (fpcr:word64)
Proof
  blastLib.BBLAST_TAC
QED

Triviality fp_arith_round_zero:
  fpcr && 0x07FFBF07w = 0w ⇒ fp_arith_round fpcr n d result = fp_arith_round 0w n d result
Proof
  strip_tac >> drule_then strip_assume_tac fpcr_zero_bit >>
  Cases_on `result` >> simp[fp_arith_round_def, fp_rounding_def]
QED

Theorem fpcr_zero_semantics:
  fpcr && 0x07FFBF07w = 0w ⇒
  (fp_unary fpcr = fp_unary 0w) ∧
  (fp_binary fpcr = fp_binary 0w) ∧
  (fp_compare fpcr = fp_compare 0w) ∧
  (fp_from_gpr fpcr = fp_from_gpr 0w) ∧
  (fp_to_gpr fpcr = fp_to_gpr 0w) ∧
  (fp_merge64 fpcr = fp_merge64 0w)
Proof
  strip_tac >> drule_then strip_assume_tac fpcr_zero_bit >>
  drule_then assume_tac (GEN_ALL fp_arith_round_zero) >>
  simp[FUN_EQ_THM, fp_unary_def, fp_binary_def, fp_compare_def,
       fp_from_gpr_def, fp_to_gpr_def, fp_merge64_def,
       fp_add_values_def, fp_mul_values_def, fp_div_values_def,
       fp_nan_result_def, fp_default_nan_def, fp_sqrt_def,
       fp_unpack_def, fp_denorm_def, fp_rounding_def]
QED

Theorem fpcr_zero_status:
  fpcr && 0x07FFBF07w = 0w ∧ result.exceptions && 0x9fw = result.exceptions ⇒
  fp_status fpcr fpsr result =
    SOME (fpsr || result.exceptions || if result.force_ufc then 8w else 0w)
Proof
  simp[fp_status_def] >> strip_tac >>
  qsuff_tac `(fpcr >>> 8) && result.exceptions = 0w` >- simp[] >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  qspec_tac (`result.exceptions`, `bits`) >> blastLib.BBLAST_TAC
QED

Triviality masked_or:
  0x9fw && ((x:word64) || y) = (0x9fw && x) || (0x9fw && y)
Proof
  blastLib.BBLAST_TAC
QED

Triviality masked_ground:
  (0w:word64) && 0x9fw = 0w ∧ (1w:word64) && 0x9fw = 1w ∧
  (2w:word64) && 0x9fw = 2w ∧ (4w:word64) && 0x9fw = 4w ∧
  (8w:word64) && 0x9fw = 8w ∧ (16w:word64) && 0x9fw = 16w
Proof
  EVAL_TAC
QED

Triviality masked_choice:
  0x9fw && (if b then (x:word64) else y) =
    (if b then 0x9fw && x else 0x9fw && y)
Proof
  Cases_on `b` >> simp[]
QED

Triviality result_exceptions_choice:
  (if b then x else y).exceptions = if b then x.exceptions else y.exceptions
Proof
  Cases_on `b` >> simp[]
QED

Triviality masked_flags:
  (0x9fw && fp_round_exceptions ieee = fp_round_exceptions ieee) ∧
  (0x9fw && (fp_arith_round 0w n d result).exceptions =
   (fp_arith_round 0w n d result).exceptions)
Proof
  conj_tac
  >- simp[fp_round_exceptions_def, masked_or, masked_choice, masked_ground] >>
  Cases_on `result` >>
  simp[fp_arith_round_def, fp_round_exceptions_def, fp_result_def,
       masked_or, masked_choice, masked_ground]
QED

Theorem scalar_fp_zero_exception_mask:
  (fp_unary 0w opu x).exceptions && 0x9fw = (fp_unary 0w opu x).exceptions ∧
  (fp_binary 0w opb x y).exceptions && 0x9fw = (fp_binary 0w opb x y).exceptions ∧
  (fp_compare 0w signal_all x y).exceptions && 0x9fw = (fp_compare 0w signal_all x y).exceptions ∧
  (fp_from_gpr 0w sf unsigned x).exceptions && 0x9fw = (fp_from_gpr 0w sf unsigned x).exceptions ∧
  (fp_to_gpr 0w sf x).exceptions && 0x9fw = (fp_to_gpr 0w sf x).exceptions
Proof
  rpt conj_tac
  >- (Cases_on `opu` >>
      simp[fp_unary_def, fp_sqrt_def, fp_unpack_def, fp_nan_result_def,
           fp_result_def, fp_denorm_def, result_exceptions_choice, masked_choice, masked_ground] >>
      Cases_on `f64_sqrt_positive roundTiesToEven x` >>
      simp[fp_rounding_def, fp_result_def, result_exceptions_choice, masked_choice, masked_ground, masked_flags])
  >- (Cases_on `opb` >>
      simp[fp_binary_def, fp_unpack_def, fp_nan_result_def, fp_denorm_def,
           fp_add_values_def, fp_mul_values_def, fp_div_values_def] >>
      Cases_on `f64_is_nan x` >> Cases_on `f64_is_nan y` >>
      simp[fp_result_def, result_exceptions_choice, masked_choice, masked_ground, masked_flags])
  >- simp[fp_compare_def, fp_unpack_def, fp_result_def, fp_denorm_def, masked_choice, masked_ground]
  >- (simp[fp_from_gpr_def] >> pairarg_tac >>
      simp[fp_result_def, masked_flags]) >>
  Cases_on `sf` >> simp[fp_to_gpr_def, fp_unpack_def] >>
  Cases_on `f64_to_int roundTiesToEven x` >> simp[fp_result_def, masked_ground] >>
  rename1 `f64_to_int roundTiesToEven x = SOME ix` >>
  PairCases_on `ix` >> simp[] >>
  rpt (CASE_TAC >> gvs[fp_result_def, masked_choice, masked_ground])
QED

val fp_impdef_rules = map EVAL
  [``ImpDefBool "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_trapping of Overflow floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_trapping of Underflow floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_trapping of Inexact floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_trapping of Input Denormal floating-point exceptions"``,
   ``ImpDefBool "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ"``]

Theorem fpcr_read:
  FPCR_read () a =
    {(Value <|FPCRType_bits := (FPCR_ref.read_from a.regstate).FPCR_Type_bits && 0x07FFBF07w|>, a)}
Proof
  simp_tac (srw_ss() ++ wordsLib.WORD_GROUND_ss)
    ([FPCR_read_def, get_FPCR_def, IMPDEF_boolean_def, Mk_FPCR_Type_def, Mk_FPCRType_def,
      sail2_concurrency_interfaceTheory.bind_def,
      sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.readS_def,
      sail2_state_monadTheory.state_result_case_def,
      pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
      pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY,
      pairTheory.pair_case_def, LET_THM,
      sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.returnS_def,
      sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.not_vec_def] @
     fp_impdef_rules)
QED

Triviality using_aarch32_false:
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  UsingAArch32 () a = {(Value F,a)}
Proof
  simp_tac (srw_ss() ++ wordsLib.WORD_GROUND_ss)
    [UsingAArch32_def, HaveAArch32_def, sail2_concurrency_interfaceTheory.bind_def,
     sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.readS_def,
     sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.returnS_def,
     sail2_state_monadTheory.state_result_case_def, sail2_state_monadTheory.assert_expS_def,
     pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
     pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY,
     pairTheory.pair_case_def, LET_THM] >>
  rpt strip_tac >> gvs[]
QED

Triviality update_vec_dec_set_bit:
  k < 64 ⇒
  update_vec_dec (w:word64) (&k) (Bit 1w) = w || 1w << k
Proof
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
       sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
       sail2_valuesTheory.update_mword_dec_def,
       sail2_valuesTheory.update_mword_bool_dec_def,
       sail2_valuesTheory.maybe_failwith_def] >>
  simp[sail2_valuesTheory.update_mword_bool_dec_def, EVAL ``bool_of_bitU (Bit (1w:word1))``, sail2_valuesTheory.nat_of_int_def,
       wordsTheory.BIT_UPDATE, wordsTheory.word_modify_def, wordsTheory.word_or_def,
       wordsTheory.word_lsl_def, fcpTheory.CART_EQ, fcpTheory.FCP_BETA] >>
  rpt strip_tac >> rename1 `i < 64` >>
  Cases_on `i = k` >> simp[wordsTheory.word_index]
QED

val zero_enable_bits = map (fn k =>
  let val index = intSyntax.term_of_int (Arbint.fromInt k)
  in EVAL ``(vec_of_bits [access_vec_dec (0w:word64) ^index] : word1)`` end)
  [8,9,10,11,12,15]

Theorem fp_process_exception_untrapped:
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  FPProcessException exc <|FPCRType_bits := 0w|> a =
    write_regS FPSR_ref
      ((FPSR_ref.read_from a.regstate) with FPSR_Type_bits :=
        (FPSR_ref.read_from a.regstate).FPSR_Type_bits ||
        case exc of
          FPExc_InvalidOp => 1w
        | FPExc_DivideByZero => 2w
        | FPExc_Overflow => 4w
        | FPExc_Underflow => 8w
        | FPExc_Inexact => 16w
        | FPExc_InputDenorm => 128w) a
Proof
  disch_then (assume_tac o MATCH_MP using_aarch32_false) >>
  Cases_on `exc` >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss ++ wordsLib.WORD_GROUND_ss)
    ([FPProcessException_def, undefined_overrideTheory.undefined_bool0_def,
      sail2_monadic_combinatorsTheory.and_boolM_def,
      sail2_concurrency_interfaceTheory.bind_def,
      sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.readS_def,
      sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.returnS_def,
      sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def, LET_THM,
      pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
      pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY,
      update_vec_dec_set_bit, v2w_F] @ zero_enable_bits)
QED
