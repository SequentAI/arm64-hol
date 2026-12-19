Theory aslFpAdd
Ancestors aslFpSpecial aslFpBinaryRatio aslFpRatio aslFpFromFixed aslFpStatus aslFpUnpack binary64 binary64Flags binary64Arith arm64Fp armv9_p4
Libs aslEvalLib wordsLib intLib RealField cv_transLib

val simple_monad = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
  pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY, pairTheory.UNCURRY_DEF, LET_THM]

Triviality unpack_with_exceptions:
  HaveAltFP () a = {(Value F,a)} ⇒
  FPUnpack__1 (w:word64) <|FPCRType_bits := 0w|> T a =
  {(Value (fp64_asl_type (fp64_to_float w), (fp64_to_float w).Sign,
    fp64_asl_value (fp64_to_float w)),a)}
Proof
  strip_tac >>
  mp_tac (Q.INST [`fp` |-> `fp64_to_float w`, `asl` |-> `a`] fp_unpack64) >>
  asm_simp_tac bool_ss [armv9_p3Theory.FPUnpack_def, armv9_p3Theory.FPUnpack__1_def, LET_THM]
QED

Triviality round_with_exceptions:
  (FPRound__2 x <|FPCRType_bits := 0w|> FPRounding_TIEEVEN T 64 a :
    (word64,exception) state_result # regstate sequential_state -> bool) =
  FPRound__1 x <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a
Proof
  simp[armv9_p3Theory.FPRound__1_def]
QED

Triviality round_zero_units:
  fp_arith_round 0w 0 1 (f64_round_integer_units roundTiesToEven negative 0) =
    fp_result (f64_with_sign negative 0w) 0w
Proof
  Cases_on `negative` >>
  CONV_TAC (LAND_CONV cv_transLib.cv_eval) >>
  CONV_TAC (RAND_CONV cv_transLib.cv_eval) >>
  REFL_TAC
QED

Triviality signed_units_zero:
  f64_is_zero x ⇒ f64_signed_units x = 0
Proof
  strip_tac >>
  `f64_code x = 0` by fs[f64_is_zero_def] >>
  simp[f64_signed_units_def, f64_units_def, f64_magnitude_endpoints]
QED

Triviality add_finite_nonzero:
  z = f64_signed_units x + f64_signed_units y ∧ z ≠ 0 ⇒
  f64_add_finite roundTiesToEven x y = f64_round_flags roundTiesToEven (z < 0) (Num (ABS z)) 1
Proof
  strip_tac >>
  simp_tac bool_ss [f64_add_finite_def, f64_round_integer_units_def, LET_THM] >>
  qpat_x_assum `z = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  `1 ≤ Num (ABS z)` by (Cases_on `z` using integerTheory.INT_NUM_CASES >> fs[]) >>
  `¬f64_is_zero (f64_round_mode roundTiesToEven (z < 0) (Num (ABS z)) 1)` by
    (irule nearest_ratio_nonzero >> asm_simp_tac bool_ss [EVAL ``0 < (1:num)``]) >>
  PURE_REWRITE_TAC [f64_round_flags_def, LET_THM] >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.pair_case_thm, pairTheory.FST, pairTheory.SND]
QED


Triviality infinity_bits:
  f64_is_inf w ⇒ f64_with_sign (f64_sign w) f64_inf = w
Proof
  strip_tac >>
  qspec_then `w` (fn t => CONV_TAC (RAND_CONV (K t))) (GEN_ALL fp64_rebuild_signed) >>
  fs[f64_is_inf_def, f64_inf_def]
QED

Triviality sign_cases:
  ((if x then 1w else 0w):word1) = not_vec (if y then 1w else 0w) ⇔ x ≠ y
Proof
  Cases_on `x` >> Cases_on `y` >> EVAL_TAC
QED

Triviality round_at_cancellation:
  f64_signed_units x + f64_signed_units y = 0 ⇒
  fp_arith_round 0w (Num (ABS (f64_signed_units x + f64_signed_units y))) 1
    (f64_add_finite roundTiesToEven x y) =
  fp_result (f64_with_sign (f64_is_zero x ∧ f64_is_zero y ∧ f64_sign x ∧ f64_sign y) 0w) 0w
Proof
  strip_tac >>
  asm_simp_tac bool_ss [f64_add_finite_def, LET_THM, round_zero_units,
    EVAL ``Num (ABS (0:int))``,
    TypeBase.distinct_of ``:rounding``] >>
  Cases_on `f64_sign x` >> Cases_on `f64_sign y` >> simp[]
QED

val add_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPUnpack__1``, ``armv9_p3$FPProcessNaNs__1``, ``armv9_p3$HaveAltFP``,
   ``armv9_p3$FPRound__2``, ``armv9_p3$FPProcessException``, ``armv9_p3$FPProcessDenorms``,
   ``armv9_p3$FPZero``, ``armv9_p3$FPInfinity``, ``armv9_p3$FPDefaultNaN__1``] I
val add_step = Lib.with_flag (aslEvalLib.exec_compset, add_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Theorem fp_add64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPAdd (x:word64) y <|FPCRType_bits := 0w|> a =
  {(Value (fp_binary 0w Fadd x y).value, fpsr_sticky (fp_binary 0w Fadd x y).exceptions a)}
Proof
  strip_tac >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  asm_simp_tac bool_ss [unpack_with_exceptions] >>
  add_step >> add_step >> add_step >> add_step >>
  asm_simp_tac bool_ss [unpack_with_exceptions, process_nans64] >>
  add_step >> add_step >> add_step >> add_step >>
  asm_simp_tac bool_ss
    ([type_zero, type_inf, GSYM f64_decode_classification, process_nans64, fp_binary_def, fp_denorm_def, fp_unpack_def,
      LET_THM, wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES,
      pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, combinTheory.K_THM,
      TypeBase.case_def_of ``:arm_fp_binary``] @ type_rws ``:word64 arm_fp_result``) >>
  Cases_on `f64_is_nan x ∨ f64_is_nan y` >>
  asm_simp_tac bool_ss ([wordsTheory.WORD_OR_CLAUSES, combinTheory.K_THM,
    wordsTheory.word_len_def, EVAL ``dimindex(:64)``] @ simple_monad @ type_rws ``:word64 arm_fp_result``) >>
  asm_simp_tac bool_ss [fp_add_values_def, f64_decode_sign, sign_cases, fp_rounding_def,
    wordsTheory.word_bit_0] >>
  Cases_on `f64_is_inf x ∧ f64_is_inf y ∧ f64_sign x ≠ f64_sign y`
  >- (asm_simp_tac bool_ss [fp_result_def, GSYM CONJ_ASSOC] >>
      simp_tac bool_ss (type_rws ``:word64 arm_fp_result``) >>
      drule_then assume_tac default_nan64 >>
      asm_simp_tac bool_ss simple_monad >>
      asm_simp_tac bool_ss
        ([fp_exception_sticky, TypeBase.case_def_of ``:FPExc``, denorm_sticky, altfp_sticky,
          combinTheory.K_THM] @ simple_monad)) >>
  Cases_on `f64_is_inf x ∨ f64_is_inf y`
  >- (Cases_on `f64_is_inf x` >> Cases_on `f64_is_inf y` >>
      imp_res_tac infinity_bits >>
      Cases_on `f64_sign x` >> Cases_on `f64_sign y` >>
      gvs[GSYM CONJ_ASSOC, fp_result_def, fpzero_infinity64,
          denorm_sticky, fpsr_sticky_zero, combinTheory.K_THM] >>
      asm_simp_tac bool_ss ([fpzero_infinity64, denorm_sticky, fpsr_sticky_zero,
         combinTheory.K_THM] @ simple_monad) >>
      metis_tac[]) >>
  full_simp_tac bool_ss [DE_MORGAN_THM] >>
  `f64_is_finite x ∧ f64_is_finite y` by simp[finite_from_tags] >>
  `float_is_finite (fp64_to_float x) ∧ float_is_finite (fp64_to_float y)` by
    asm_rewrite_tac[GSYM f64_decode_classification] >>
  asm_simp_tac bool_ss [fp64_asl_value_def, binary_ieeeTheory.float_is_finite_float_value,
    TypeBase.case_def_of ``:float_value``] >>
  qabbrev_tac `z = f64_signed_units x + f64_signed_units y` >>
  qabbrev_tac `value = float_to_real (fp64_to_float x) + float_to_real (fp64_to_float y)` >>
  `value = (if z < 0 then -(&Num (ABS z) / (&1 * 2r pow 1074))
            else &Num (ABS z) / (&1 * 2r pow 1074))` by
    (unabbrev_all_tac >> irule binary64_add_real >> simp[]) >>
  `realFromFrac 0 10 = 0` by simp[lem_numTheory.realFromFrac_def] >>
  Cases_on `z = 0`
  >- (`value = 0` by asm_simp_tac (srw_ss()) [realTheory.REAL_DIV_LZERO] >>
      `f64_signed_units x + f64_signed_units y = 0` by fs[Abbr `z`] >>
      `fp_arith_round 0w (Num (ABS z)) 1 (f64_add_finite roundTiesToEven x y) =
       fp_result (f64_with_sign (f64_is_zero x ∧ f64_is_zero y ∧ f64_sign x ∧ f64_sign y) 0w) 0w`
        by (qpat_x_assum `Abbrev (z = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
            irule round_at_cancellation >> asm_rewrite_tac[]) >>
      Cases_on `f64_is_zero x` >> Cases_on `f64_is_zero y` >>
      Cases_on `f64_sign x` >> Cases_on `f64_sign y` >>
      asm_simp_tac bool_ss ([EVAL ``(1w:word1) ≠ 0w``, EVAL ``(0w:word1) ≠ 1w``,
        TypeBase.distinct_of ``:FPRounding``, fpzero_infinity64, fp_result_def,
        denorm_sticky, fpsr_sticky_zero, combinTheory.K_THM] @ simple_monad @
        type_rws ``:word64 arm_fp_result``) >>
      simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss) [] >>
      asm_simp_tac bool_ss ([fpzero_infinity64, denorm_sticky, fpsr_sticky_zero,
        combinTheory.K_THM] @ simple_monad) >>
      CONV_TAC (DEPTH_CONV wordsLib.WORD_GROUND_CONV) >>
      REFL_TAC) >>
  `¬(f64_is_zero x ∧ f64_is_zero y)` by
    (strip_tac >> fs[Abbr `z`, signed_units_zero]) >>
  `0 < Num (ABS z)` by (Cases_on `z` using integerTheory.INT_NUM_CASES >> fs[]) >>
  `Num (ABS z) ≠ 0` by decide_tac >>
  `value ≠ 0` by
    (qpat_x_assum `value = if _ then _ else _` (PURE_ONCE_REWRITE_TAC o single) >>
     Cases_on `z < 0` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0, realTheory.REAL_DIV_ZERO,
       realTheory.REAL_MUL_LID, realTheory.POW_NZ, realTheory.REAL_OF_NUM_EQ,
       EVAL ``(2:real) ≠ 0``]) >>
  `f64_add_finite roundTiesToEven x y =
    f64_round_flags roundTiesToEven (z < 0) (Num (ABS z)) 1` by
    (irule add_finite_nonzero >> fs[Abbr `z`]) >>
  simp_tac bool_ss [round_with_exceptions, GSYM CONJ_ASSOC] >>
  mp_tac (Q.INST [`n` |-> `Num (ABS z)`, `d` |-> `1n`,
       `v` |-> `value`, `negative` |-> `(z:int) < 0`,
       `result` |-> `fp_arith_round 0w (Num (ABS z)) 1
         (f64_round_flags roundTiesToEven (z < 0) (Num (ABS z)) 1)`] fp_round_ratio64) >>
  impl_tac >- asm_simp_tac bool_ss [EVAL ``0 < (1:num)``, boolTheory.REFL_CLAUSE] >>
  disch_then (assume_tac o REWRITE_RULE [GSYM round_with_exceptions]) >>
  qpat_x_assum `value = if _ then _ else _` kall_tac >>
  `¬(f64_is_zero x ∧ f64_is_zero y ∧
       (if f64_sign x then (1w:word1) else 0w) = (if f64_sign y then 1w else 0w))` by
     (strip_tac >> fs[]) >>
  asm_simp_tac bool_ss ([denorm_sticky, altfp_sticky,
    combinTheory.K_THM] @ simple_monad)
QED

Triviality flip_sign:
  f64_with_sign (¬f64_sign w) w = w ⊕ 0x8000000000000000w
Proof
  `(w2w (w ⊕ 0x8000000000000000w):63 word) = w2w (w:word64)` by
    blastLib.BBLAST_TAC >>
  `f64_code (w ⊕ 0x8000000000000000w) = f64_code w` by
    (pop_assum (mp_tac o AP_TERM ``w2n : 63 word -> num``) >>
     simp[wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def, f64_code_def]) >>
  qspec_then `w ⊕ 0x8000000000000000w` (fn th => CONV_TAC (RAND_CONV (K th)))
    (GEN_ALL fp64_rebuild_signed) >>
  asm_simp_tac bool_ss [f64_decode_flip_sign, f64_with_sign_def] >>
  simp[f64_code_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def, arithmeticTheory.MOD_MULT_MOD] >>
  `w2n w MOD 0x8000000000000000 < 0x8000000000000000` by simp[arithmeticTheory.MOD_LESS] >>
  `w2n w MOD 0x8000000000000000 < 0x10000000000000000` by decide_tac >>
  asm_simp_tac bool_ss [arithmeticTheory.LESS_MOD]
QED

Triviality flipped_asl_type:
  fp64_asl_type (fp64_to_float (y ⊕ 0x8000000000000000w)) =
    fp64_asl_type (fp64_to_float y)
Proof
  simp[f64_decode_flip_sign, fp64_asl_type_def, binary_ieeeTheory.float_negate_def,
    binary_ieeeTheory.float_is_signalling_def, binary_ieeeTheory.float_is_nan_def,
    binary_ieeeTheory.float_is_infinite_def, binary_ieeeTheory.float_is_zero,
    binary_ieeeTheory.float_value_def, binary_ieeeTheory.float_is_subnormal_def] >>
  Cases_on `(fp64_to_float y).Exponent = -1w` >>
  Cases_on `(fp64_to_float y).Significand = 0w` >>
  asm_rewrite_tac (type_rws ``:float_value``)
QED

Triviality flipped_asl_value:
  fp64_asl_value (fp64_to_float (y ⊕ 0x8000000000000000w)) =
    -fp64_asl_value (fp64_to_float y)
Proof
  Cases_on `float_is_finite (fp64_to_float y)`
  >- asm_simp_tac bool_ss ([f64_decode_flip_sign, fp64_asl_value_def,
       binary_ieeeTheory.float_is_finite_float_negate, binary_ieeeTheory.float_is_finite_float_value,
       binary_ieeeTheory.float_to_real_negate] @ type_rws ``:float_value``) >>
  `((fp64_to_float y).Sign : word1) = 0w ∨ (fp64_to_float y).Sign = 1w` by
    blastLib.BBLAST_TAC >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    ([f64_decode_flip_sign, fp64_asl_value_def, binary_ieeeTheory.float_is_finite_Exponent,
      binary_ieeeTheory.float_value_def, binary_ieeeTheory.float_negate_def,
      realTheory.REAL_NEG_NEG, realTheory.REAL_NEG_0] @ type_rws ``:(52,11) float``) >>
  Cases_on `(fp64_to_float y).Significand = 0w` >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    ([realTheory.REAL_NEG_NEG, realTheory.REAL_NEG_0, combinTheory.K_THM,
      EVAL ``¬(0w:word1) = 1w``, EVAL ``¬(1w:word1) = 1w``] @
     type_rws ``:float_value``)
QED

Triviality flipped_asl_sign:
  (fp64_to_float (y ⊕ 0x8000000000000000w)).Sign = ¬(fp64_to_float y).Sign
Proof
  simp[f64_decode_flip_sign, binary_ieeeTheory.float_negate_def]
QED

Triviality add_sub_signs:
  ((¬b:word1) = 0w ⇔ b = 1w) ∧
  ((¬b:word1) = 1w ⇔ b = 0w) ∧
  (not_vec b : word1) = ¬b
Proof
  simp[sail2_operators_mwordsTheory.not_vec_def] >> blastLib.BBLAST_TAC
QED

val sub_step = Lib.with_flag (aslEvalLib.exec_compset, add_cmp) aslEvalLib.EXEC_RHS_STEP_TAC

Theorem fp_sub64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPSub (x:word64) y <|FPCRType_bits := 0w|> a =
  {(Value (fp_binary 0w Fsub x y).value, fpsr_sticky (fp_binary 0w Fsub x y).exceptions a)}
Proof
  strip_tac >>
  Cases_on `f64_is_nan x ∨ f64_is_nan y`
  >- (add_step >> add_step >> add_step >> add_step >>
      add_step >> add_step >> add_step >> add_step >>
      add_step >> add_step >> add_step >> add_step >>
      add_step >> add_step >> add_step >> add_step >>
      add_step >> add_step >> add_step >> add_step >>
      asm_simp_tac bool_ss [unpack_with_exceptions] >>
      add_step >> add_step >> add_step >> add_step >>
      asm_simp_tac bool_ss [unpack_with_exceptions, process_nans64] >>
      add_step >> add_step >> add_step >> add_step >>
      asm_simp_tac bool_ss
        ([process_nans64, fp_binary_def, fp_unpack_def, LET_THM,
          wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES, combinTheory.K_THM] @
          simple_monad @ type_rws ``:word64 arm_fp_result``)) >>
  qabbrev_tac `yflip = y ⊕ 0x8000000000000000w` >>
  `¬(f64_is_nan x ∨ f64_is_nan yflip)` by
    (fs[Abbr `yflip`, f64_decode_classification, f64_decode_flip_sign,
        binary_ieeeTheory.float_is_nan_def, binary_ieeeTheory.float_negate_def,
        binary_ieeeTheory.float_value_def] >>
     Cases_on `(fp64_to_float y).Exponent = -1w` >>
     Cases_on `(fp64_to_float y).Significand = 0w` >> fs[]) >>
  `fp_binary 0w Fsub x y = fp_binary 0w Fadd x yflip` by
    asm_simp_tac bool_ss
      ([fp_binary_def, fp_unpack_def, fp_denorm_def, flip_sign, Abbr `yflip`,
        wordsTheory.word_bit_0, wordsTheory.WORD_OR_CLAUSES] @ simple_monad @
        [TypeBase.case_def_of ``:arm_fp_binary``]) >>
  qpat_assum `fp_binary 0w Fsub x y = _` (PURE_ONCE_REWRITE_TAC o single) >>
  `FPAdd x yflip <|FPCRType_bits := 0w|> a =
    {(Value (fp_binary 0w Fadd x yflip).value,
      fpsr_sticky (fp_binary 0w Fadd x yflip).exceptions a)}` by
      (irule fp_add64 >> asm_rewrite_tac[]) >>
  pop_assum (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  add_step >> add_step >> add_step >> add_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  asm_simp_tac bool_ss [unpack_with_exceptions] >>
  add_step >> add_step >> add_step >> add_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  asm_simp_tac bool_ss [unpack_with_exceptions, process_nans64] >>
  add_step >> add_step >> add_step >> add_step >>
  sub_step >> sub_step >> sub_step >> sub_step >>
  asm_simp_tac bool_ss ([process_nans64, wordsTheory.word_len_def, EVAL ``dimindex(:64)``] @ simple_monad) >>
  qpat_assum `Abbrev (yflip = _)`
    (PURE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp_tac bool_ss [flipped_asl_type, flipped_asl_value, flipped_asl_sign,
    add_sub_signs, wordsTheory.WORD_NOT_NOT, realTheory.real_sub]
QED
