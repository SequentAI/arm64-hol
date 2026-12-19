Theory aslFpToFixed
Ancestors aslFpUnpack aslFpControl aslFpStatus armv9_p3 armv9_p4 arm64Fp binary64 binary64Arith binary_ieee intreal
Libs aslEvalLib wordsLib intLib RealField

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Triviality conv_constants:
  realFromFrac 0 10 = 0 ∧ realFromFrac 5 10 = 1 / 2 ∧
  realPowInteger (realFromFrac 20 10) 0 = 1
Proof
  simp[lem_numTheory.realFromFrac_def, realPowInteger_of_num] >>
  rpt conj_tac >> RealField.REAL_FIELD_TAC
QED

Triviality satq_signed:
  SatQ z (&dimindex(:α)) F a =
    {(Value
      ((if &(2 ** (dimindex(:α) - 1)) - 1 < z then
           i2w (&(2 ** (dimindex(:α) - 1)) - 1)
        else if z < -&(2 ** (dimindex(:α) - 1)) then
           i2w (-&(2 ** (dimindex(:α) - 1)))
        else i2w z : α word),
       z < -&(2 ** (dimindex(:α) - 1)) ∨ &(2 ** (dimindex(:α) - 1)) - 1 < z),a)}
Proof
  assume_tac (INST_TYPE [alpha |-> ``:α``] wordsTheory.DIMINDEX_GT_0) >>
  `(&dimindex(:α) - 1:int) = &(dimindex(:α) - 1)` by intLib.ARITH_TAC >>
  `0 ≤ (&dimindex(:α) - 1:int)` by intLib.ARITH_TAC >>
  Cases_on `z < -&(2 ** (dimindex(:α) - 1))` >>
  Cases_on `&(2 ** (dimindex(:α) - 1)) - 1 < z` >>
  simp[SatQ_def, SignedSatQ_def, LET_THM, armv9_p1Theory.id_def, integerTheory.int_gt,
       integer_subrange_word, wordsTheory.word_len_def,
       sail2_valuesTheory.pow2_def, sail2_valuesTheory.pow0_def, sail2_valuesTheory.nat_of_int_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.assert_expS_def, sail2_state_monadTheory.returnS_def,
       undefined_overrideTheory.undefined_bool0_def,
       undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bitvector0_def,
       sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def] >>
  asm_simp_tac bool_ss [sail2_state_monadTheory.returnS_def,
    pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
    pred_setTheory.UNION_EMPTY, pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
    sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
    pairTheory.UNCURRY_DEF]
QED

Triviality fp_type_nan:
  fp64_asl_type fp = FPType_SNaN ∨ fp64_asl_type fp = FPType_QNaN ⇔ float_is_nan fp
Proof
  simp[fp64_asl_type_def, binary_ieeeTheory.float_is_signalling_def] >> rw[] >> gvs[]
QED

Triviality float_to_int_nearest_even:
  float_value (fp:('t,'w) float) = Float number ⇒
  float_to_int roundTiesToEven fp =
    SOME (if 1 / 2 < number - real_of_int (flr number) ∨
        number - real_of_int (flr number) = 1 / 2 ∧ ODD (Num (ABS (flr number)))
      then flr number + 1 else flr number)
Proof
  strip_tac >>
  qspec_then `number` strip_assume_tac intrealTheory.INT_FLOOR_BOUNDS >>
  asm_simp_tac (srw_ss()) [binary_ieeeTheory.float_to_int_def, LET_THM,
    intrealTheory.INT_CEILING_INT_FLOOR] >>
  qabbrev_tac `lower = flr number` >>
  qabbrev_tac `err = number - real_of_int lower` >>
  `0 ≤ err` by (qunabbrev_tac `err` >> RealField.REAL_ASM_ARITH_TAC) >>
  asm_simp_tac std_ss [realTheory.abs] >>
  Cases_on `err < 1 / 2`
  >- (`¬(1 / 2 < err) ∧ err ≠ 1 / 2` by RealField.REAL_ASM_ARITH_TAC >>
      asm_simp_tac std_ss []) >>
  `real_of_int lower ≠ number` by
    (qunabbrev_tac `err` >> RealField.REAL_ASM_ARITH_TAC) >>
  Cases_on `err = 1 / 2`
  >- (Cases_on `EVEN (Num (ABS lower))` >>
      asm_simp_tac std_ss [arithmeticTheory.ODD_EVEN, realTheory.REAL_LT_REFL]) >>
  `1 / 2 < err` by RealField.REAL_ASM_ARITH_TAC >> asm_simp_tac std_ss []
QED

Triviality float_to_int_exact_iff_floor:
  float_value (fp:('t,'w) float) = Float number ∧
  float_to_int roundTiesToEven fp = SOME rounded ⇒
  (number = real_of_int rounded ⇔ number = real_of_int (flr number))
Proof
  strip_tac >>
  drule float_to_int_nearest_even >> simp [] >> disch_tac >>
  qspec_then `number` strip_assume_tac intrealTheory.INT_FLOOR_BOUNDS >>
  qabbrev_tac `lower = flr number` >>
  qabbrev_tac `err = number - real_of_int lower` >>
  Cases_on `1 / 2 < err ∨ err = 1 / 2 ∧ ODD (Num (ABS lower))` >>
  asm_simp_tac std_ss [] >>
  fs[Abbr `err`, intrealTheory.real_of_int_add, intrealTheory.real_of_int_num] >>
  RealField.REAL_ASM_ARITH_TAC
QED

Definition nearest_integer_def:
  nearest_integer (v:real) =
    let lower = flr v in
    let error = v - real_of_int lower in
      if 1 / 2 < error ∨ error = 1 / 2 ∧ ODD (Num (ABS lower))
      then lower + 1 else lower
End

Triviality nearest_integer_exact:
  nearest_integer (real_of_int i) = i
Proof
  `flr (real_of_int i) = i` by
    simp[intrealTheory.INT_FLOOR, intrealTheory.real_of_int_monotonic,
         intrealTheory.real_of_int_add, realTheory.REAL_LT_ADDR] >>
  simp[nearest_integer_def, LET_THM,
       realTheory.REAL_SUB_REFL, EVAL ``(1:real) / 2 < 0``,
       EVAL ``(0:real) = 1 / 2``]
QED

Triviality infinity_saturates:
  9223372036854775808 < (&(2 ** 1000000):int)
Proof
  PURE_REWRITE_TAC [integerTheory.INT_LT] >>
  PURE_ONCE_REWRITE_TAC [GSYM (EVAL ``(2:num) ** 63``)] >>
  simp_tac (bool_ss ++ numSimps.ARITH_ss) [arithmeticTheory.EXP_EXP_LT_MONO]
QED

Definition fixed_from_asl_def:
  fixed_from_asl sf fp =
    let v = fp64_asl_value fp in
    let i = nearest_integer v in
    let (lo,hi) = if sf then (-9223372036854775808,9223372036854775807)
                  else (-2147483648,2147483647) in
      if float_is_nan fp then (0:int,1w:word64)
      else if hi < i then (hi,1w)
      else if i < lo then (lo,1w)
      else (i, if v ≠ real_of_int (flr v) then 16w else 0w)
End

Triviality fp_to_gpr_asl:
  fixed_from_asl sf (fp64_to_float x) = (i,raised) ⇒
  fp_to_gpr 0w sf x =
    fp_result (if sf then i2w i else w2w (i2w i : word32)) raised
Proof
  simp_tac bool_ss [fixed_from_asl_def, fp_to_gpr_def, fp_unpack_def, LET_THM,
      f64_decode_classification, EVAL ``word_bit 24 (0w:word64)``,
      EVAL ``word_bit 0 (0w:word64)``,
      wordsTheory.WORD_OR_CLAUSES] >>
  Cases_on `float_value (fp64_to_float x)`
  >~ [`float_value (fp64_to_float x) = Float _`] >- (
    rename1 `float_value (fp64_to_float x) = Float number` >>
    `float_to_int roundTiesToEven (fp64_to_float x) = SOME (nearest_integer number)` by
      (simp_tac bool_ss [nearest_integer_def, LET_THM] >>
       irule float_to_int_nearest_even >> first_assum ACCEPT_TAC) >>
    `number = real_of_int (nearest_integer number) ⇔ number = real_of_int (flr number)` by
      (irule (INST_TYPE [mk_vartype "'t" |-> ``:52``, mk_vartype "'w" |-> ``:11``]
                float_to_int_exact_iff_floor) >>
       qexists_tac `fp64_to_float x` >> asm_rewrite_tac[]) >>
    Cases_on `sf` >>
    asm_simp_tac (srw_ss()) [fp64_asl_value_def, f64_to_int_correct,
      binary_ieeeTheory.float_is_nan_def,
      wordsTheory.WORD_OR_CLAUSES, fp_result_def] >>
    rpt (COND_CASES_TAC >> gvs[fp_result_def]) >>
    `F` suffices_by simp[] >>
    qpat_x_assum `_ < nearest_integer _` mp_tac >>
    qpat_x_assum `nearest_integer _ < _` mp_tac >>
    rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  `f64_to_int roundTiesToEven x = NONE` by
     asm_simp_tac (srw_ss()) [f64_to_int_correct, binary_ieeeTheory.float_to_int_def] >>
  Cases_on `sf` >>
  asm_simp_tac (srw_ss()) [fp64_asl_value_def, binary_ieeeTheory.float_is_nan_def] >>
  simp_tac std_ss [fp_result_def, wordsTheory.WORD_OR_CLAUSES,
    optionTheory.OPTION_MAP_DEF, optionTheory.option_case_def,
    TypeBase.case_def_of ``:float_value``, pairTheory.UNCURRY_DEF] >>
  `(2:real) pow 1000000 = real_of_int (&(2 ** 1000000))` by
    simp_tac bool_ss [intrealTheory.real_of_int_num, realTheory.REAL_OF_NUM_POW] >>
  `-((2:real) pow 1000000) = real_of_int (-&(2 ** 1000000))` by
    asm_simp_tac bool_ss [intrealTheory.real_of_int_neg] >>
  Cases_on `f64_sign x` >>
  asm_simp_tac bool_ss
    [f64_decode_sign, EVAL ``(0w:word1) = 1w``, nearest_integer_exact,
     optionTheory.OPTION_MAP_DEF, optionTheory.option_case_def] >>
  qabbrev_tac `huge = (&(2 ** 1000000):int)` >>
  qpat_assum `Abbrev (huge = _)` (fn eq =>
    assume_tac (PURE_ONCE_REWRITE_RULE [SYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]
      infinity_saturates)) >>
  `9223372036854775807 < huge ∧ 2147483647 < huge ∧
    ¬(9223372036854775807 < -huge) ∧ ¬(2147483647 < -huge) ∧
    -huge < -9223372036854775808 ∧ -huge < -2147483648` by
    (qpat_x_assum `9223372036854775808 < huge` mp_tac >>
     rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  asm_simp_tac bool_ss [fp_result_def, pairTheory.UNCURRY_DEF, pairTheory.PAIR_EQ] >>
  strip_tac >> asm_rewrite_tac[]
QED

val conv_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPUnpack__1``, ``armv9_p3$FPProcessException``,
   ``armv9_p3$HaveAltFP``, ``armv9_p3$SatQ``, ``armv9_p1$integer_access``,
   ``lem_num$realPowInteger``]
  (computeLib.add_thms [conv_constants])

val conv_step = Lib.with_flag (aslEvalLib.exec_compset, conv_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

val signed_satq_at = SIMP_RULE (srw_ss() ++ intReduce.INT_REDUCE_ss) [] o
  (fn ty => INST_TYPE [alpha |-> ty] satq_signed)

fun fp_to_fixed_tac ty sf lo hi =
  let
    val convert = Term.inst [alpha |-> ty] ``λ(i:int). w2w (i2w i : 'a word) : word64``
  in
  strip_tac >>
  conv_step >> conv_step >> conv_step >> conv_step >>
  conv_step >> conv_step >> conv_step >> conv_step >>
  PURE_REWRITE_TAC [unpack_explicit] >>
  qpat_assum `HaveAltFP () a = _` (fn alt =>
    PURE_REWRITE_TAC [MATCH_MP fp_unpack64 (CONJ alt (REFL ``fp64_to_float x``))]) >>
  conv_step >> conv_step >>
  PURE_REWRITE_TAC [conv_constants, access_parity, realTheory.REAL_MUL_RID,
    realTheory.real_gt, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [fp_type_nan, TypeBase.case_def_of ``:FPRounding``] >>
  Cases_on `float_is_nan (fp64_to_float x)` >>
  asm_rewrite_tac[] >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
    TypeBase.case_def_of ``:FPExc``] >>
  conv_step >> conv_step >> conv_step >> conv_step >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:FPRounding``] >>
  PURE_REWRITE_TAC [signed_satq_at ty] >>
  conv_step >> conv_step >> conv_step >> conv_step >>
  qmatch_goalsub_abbrev_tac `real_of_int (intreal$INT_FLOOR numval)` >>
  qmatch_goalsub_abbrev_tac `^hi < rounded` >>
  qabbrev_tac `inexact ⇔ numval ≠ real_of_int (intreal$INT_FLOOR numval)` >>
  `(numval - real_of_int (intreal$INT_FLOOR numval) ≠ 0) ⇔ inexact` by
     simp[Abbr `inexact`, realTheory.REAL_SUB_0] >>
  pop_assum (PURE_REWRITE_TAC o single) >>
  `rounded = nearest_integer numval` by
    simp[Abbr `rounded`, nearest_integer_def, LET_THM] >>
  `float_is_nan (fp64_to_float x) ⇒ rounded = 0 ∧ ¬inexact` by
    (strip_tac >>
     `numval = 0` by
       (Cases_on `float_value (fp64_to_float x)` >>
        gvs[Abbr `numval`, fp64_asl_value_def, binary_ieeeTheory.float_is_nan_def]) >>
     `nearest_integer 0 = 0` by
       (mp_tac (Q.INST [`i` |-> `0:int`] nearest_integer_exact) >> simp[]) >>
     fs[Abbr `inexact`, EVAL ``intreal$INT_FLOOR 0``]) >>
  `fp_to_gpr 0w ^sf x =
     fp_result
       (^convert (if float_is_nan (fp64_to_float x) then 0:int
                  else if ^hi < rounded then ^hi
                  else if rounded < ^lo then ^lo
                  else rounded))
       (if float_is_nan (fp64_to_float x) ∨
           ^hi < rounded ∨ rounded < ^lo then 1w
        else if inexact then 16w else 0w)` by
    (CONV_TAC (DEPTH_CONV BETA_CONV) >>
     simp_tac bool_ss [wordsTheory.w2w_id] >>
     irule (SIMP_RULE bool_ss [] (Q.INST [`sf` |-> `^sf`] fp_to_gpr_asl)) >>
     simp_tac bool_ss [fixed_from_asl_def, LET_THM, pairTheory.UNCURRY_DEF, wordsTheory.w2w_id] >>
     qpat_assum `Abbrev (numval = _)`
       (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `Abbrev (inexact ⇔ _)`
       (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `rounded = nearest_integer _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     rpt (COND_CASES_TAC >> asm_simp_tac bool_ss [])) >>
  qpat_assum `fp_to_gpr 0w ^sf x = _` (PURE_REWRITE_TAC o single) >>
  qpat_x_assum `rounded = nearest_integer _` kall_tac >>
  qpat_assum `float_is_nan _ ⇒ _` (fn cond => FIRST
    [qpat_assum `float_is_nan _` (strip_assume_tac o MATCH_MP cond),
     ALL_TAC]) >>
  PURE_REWRITE_TAC [fp_result_def] >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    [wordsTheory.w2w_w2w, wordsTheory.w2w_id] >>
  Cases_on `rounded < ^lo` >>
  Cases_on `^hi < rounded` >>
  Cases_on `inexact` >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
    fpsr_sticky_return, TypeBase.case_def_of ``:FPExc``] >>
  conv_step >> conv_step >>
  asm_simp_tac (srw_ss()) [fpsr_sticky_or, fpsr_sticky_zero,
    wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS, wordsTheory.WORD_OR_CLAUSES,
    sail2_state_monadTheory.returnS_def] >>
  fs[] >>
  rpt (qpat_x_assum `(i:int) < j` mp_tac) >>
  rpt (qpat_x_assum `(rounded:int) = 0` mp_tac) >>
  rpt (pop_assum kall_tac) >> intLib.ARITH_TAC
  end

Theorem fp_to_fixed32:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPToFixed (x:word64) 0 F <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 32 a =
  bindS (read_regS FPSR_ref) (λfpsr.
    seqS (write_regS FPSR_ref
      (fpsr with FPSR_Type_bits := fpsr.FPSR_Type_bits || (fp_to_gpr 0w F x).exceptions))
      (returnS (w2w (fp_to_gpr 0w F x).value : word32))) a
Proof
  fp_to_fixed_tac ``:32`` ``F`` ``-2147483648:int`` ``2147483647:int``
QED

Theorem fp_to_fixed64:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  FPToFixed (x:word64) 0 F <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a =
  bindS (read_regS FPSR_ref) (λfpsr.
    seqS (write_regS FPSR_ref
      (fpsr with FPSR_Type_bits := fpsr.FPSR_Type_bits || (fp_to_gpr 0w T x).exceptions))
      (returnS ((fp_to_gpr 0w T x).value))) a
Proof
  fp_to_fixed_tac ``:64`` ``T`` ``-9223372036854775808:int`` ``9223372036854775807:int``
QED
