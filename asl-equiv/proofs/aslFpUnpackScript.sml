Theory aslFpUnpack
Ancestors aslLemmas arm64Fp binary_ieee binary64 lem_num armv9_p1 armv9_p3 intreal real
Libs aslEvalLib intLib wordsLib

(* Keep the ASL infinity sentinel symbolic. *)
val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

val (power_eq, _) =
  Defn.tprove_no_defn ((realPowInteger_def, realPowInteger_ind),
    WF_REL_TAC `measure (λ(r,i). Num (ABS i))` >> intLib.ARITH_TAC)

Theorem realPowInteger_of_num:
  ∀n x. realPowInteger x (&n) = x pow n
Proof
  Induct >> gen_tac >>
  once_rewrite_tac[power_eq] >>
  simp[integerTheory.INT_GT, integerTheory.INT_LT, integerTheory.INT_SUB,
       realTheory.pow, realTheory.REAL_MUL_COMM]
QED

Theorem realPowInteger_neg_of_num:
  ∀n x. realPowInteger x (-&n) = inv (x pow n)
Proof
  Induct >> gen_tac >>
  once_rewrite_tac[power_eq] >>
  simp[integerTheory.INT_GT, integerTheory.INT_NEG_GT0, integerTheory.INT_LT, realTheory.pow] >>
  `(-&SUC n + 1 : int) = -&n` by intLib.ARITH_TAC >>
  Cases_on `x = 0` >>
  simp[realTheory.real_div, realTheory.REAL_INV_MUL, realTheory.POW_NZ,
       realTheory.REAL_MUL_COMM]
QED

Triviality realPowInteger_sub_of_num:
  ∀m n x. x ≠ 0 ⇒ realPowInteger x (&m - &n) = x pow m / x pow n
Proof
  Induct_on `n` >> rpt gen_tac >> strip_tac
  >- simp[realPowInteger_of_num] >>
  namedCases_on `m` ["", "k"]
  >- simp[integerTheory.INT_SUB_LZERO, realPowInteger_neg_of_num, realTheory.real_div] >>
  `(&SUC k - &SUC n : int) = &k - &n` by intLib.ARITH_TAC >>
  simp[realTheory.pow, realTheory.REAL_DIV_LMUL_CANCEL]
QED

Triviality twice:
  (20:real) / 10 = 2
Proof
  CONV_TAC SYM_CONV >> simp[REAL_EQ_RDIV_EQ, REAL_LT, REAL_OF_NUM_MUL]
QED

Triviality unpack_constants:
  realFromFrac 0 10 = 0 ∧ realFromFrac 10 10 = 1 ∧ realFromFrac 20 10 = 2
Proof
  simp[lem_numTheory.realFromFrac_def, twice, REAL_DIV_LZERO, REAL_DIV_REFL]
QED

val cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$HaveAltFP``, ``lem_num$realPowInteger``]
  (computeLib.add_thms [unpack_constants])

val unpack_step = Lib.with_flag (aslEvalLib.exec_compset, cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Triviality scale_subnormal:
  (2:real) / 2 pow 1023 = inv (2 pow 1022)
Proof
  `1023 = SUC 1022` by decide_tac >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[realTheory.pow, real_div, REAL_INV_MUL, POW_NZ, REAL_MUL_ASSOC, REAL_MUL_RINV]
QED

Triviality sign_extract:
  v2w [(w:word64) ' 63] = ((63 >< 63) w : word1)
Proof
  Cases_on `(w:word64) ' 63` >>
  asm_simp_tac bool_ss [bitstringTheory.v2w_T, bitstringTheory.v2w_F] >>
  pop_assum mp_tac >> blastLib.BBLAST_TAC
QED

Triviality fraction_msb:
  (vec_of_bits [access_vec_dec (w:52 word) 51] : word1) = 1w ⇔ word_msb w
Proof
  simp[vec_of_bits_msb |> SIMP_RULE (srw_ss()) [] |> INST_TYPE [alpha |-> ``:52``]
       |> SIMP_RULE (srw_ss()) [], word1_flag]
QED

val simple_monad =
  [sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.bindS_def,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.UNION_EMPTY, sail2_state_monadTheory.state_result_case_def,
   pairTheory.pair_case_def, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM]

Definition fp64_asl_type_def:
  fp64_asl_type (fp:(52,11) float) =
    if float_is_signalling fp then FPType_SNaN
    else if float_is_nan fp then FPType_QNaN
    else if float_is_infinite fp then FPType_Infinity
    else if float_is_zero fp then FPType_Zero
    else if float_is_subnormal fp then FPType_Denormal
    else FPType_Nonzero
End

Definition fp64_asl_value_def:
  fp64_asl_value (fp:(52,11) float) =
    case float_value fp of
      Float x => x
    | Infinity => if fp.Sign = 1w then -(2 pow 1000000) else 2 pow 1000000
    | NaN => 0
End

Theorem fp_unpack64:
  HaveAltFP () asl = {(Value F,asl)} ∧ fp = fp64_to_float w ⇒
  FPUnpack (w:word64) <|FPCRType_bits := 0w|> asl =
  {(Value (fp64_asl_type fp,fp.Sign,fp64_asl_value fp), asl)}
Proof
  REWRITE_TAC [fp64_asl_type_def, fp64_asl_value_def] >>
  strip_tac >>
  unpack_step >> unpack_step >> unpack_step >> unpack_step >>
  unpack_step >> unpack_step >> unpack_step >> unpack_step >>
  unpack_step >> unpack_step >> unpack_step >> unpack_step >>
  unpack_step >> unpack_step >> unpack_step >> unpack_step >>
  simp[float_value_def, float_is_signalling_def, float_is_nan_def,
       float_is_infinite_def, float_is_zero, float_is_subnormal_def,
       machine_ieeeTheory.fp64_to_float_def, sign_extract, fraction_msb,
       IsZero_def, EVAL ``zeros 52 : 52 word``,
       IsOnes_def, EVAL ``sail_ones 11 : word11``] >>
  qabbrev_tac `exponent : word11 = (62 >< 52) w` >>
  qabbrev_tac `fraction : 52 word = (51 >< 0) w` >>
  qabbrev_tac `sign : word1 = (63 >< 63) w` >>
  PURE_REWRITE_TAC [EVAL ``(-1w : word11)``] >>
  Cases_on `exponent = 2047w`
  >- (
    Cases_on `fraction = 0w` >>
    gvs (simple_monad @ [unpack_constants,
      realPowInteger_of_num, REAL_DIV_LZERO]) >>
    Cases_on `word_msb fraction` >> gvs simple_monad) >>
  Cases_on `exponent = 0w` >>
  Cases_on `fraction = 0w` >>
  Cases_on `sign = 0w` >>
  `sign = 0w ∨ sign = 1w` by blastLib.BBLAST_TAC >>
  gvs (simple_monad @ [unpack_constants,
      realPowInteger_of_num, realPowInteger_neg_of_num, realPowInteger_sub_of_num,
      lemTheory.w2ui_def, integerTheory.INT_INJ, intrealTheory.real_of_int_num, float_to_real_def,
      scale_subnormal, REAL_DIV_LZERO, REAL_DIV_REFL, realTheory.pow0, realTheory.POW_1,
      wordsTheory.INT_MAX_def, REAL_MUL_ASSOC, REAL_MUL_LNEG]) >>
  simp[real_div, REAL_MUL_ASSOC]
QED

(* Infinity ordering is adapted from the HOL Armv8 ASL equivalence proof. *)
Triviality fp64_largest_bound:
  binary_ieee$largest (:52 # 11) < (2 : real) pow 2048
Proof
  simp[binary_ieeeTheory.largest, REAL_OF_NUM_POW] >>
  RealField.REAL_ARITH_TAC
QED

Triviality fp64_value_bounds:
  binary_ieee$float_value (fp : (52, 11) binary_ieee$float) =
    binary_ieee$Float number ⇒
  -(2 pow 1000000) < number ∧ number < (2 : real) pow 1000000
Proof
  strip_tac >>
  drule (SIMP_RULE (srw_ss()) []
    (INST_TYPE [alpha |-> ``:52``, beta |-> ``:11``]
      binary_ieeeTheory.float_bounds)) >> strip_tac >>
  `binary_ieee$largest (:52 # 11) < (2 : real) pow 1000000` by (
    irule REAL_LT_TRANS >> qexists_tac `(2 : real) pow 2048` >>
    conj_tac >- ACCEPT_TAC fp64_largest_bound >>
    irule REAL_POW_MONO_LT >> simp[]) >>
  conj_tac
  >- (
    irule REAL_LTE_TRANS >>
    qexists_tac `-binary_ieee$largest (:52 # 11)` >> simp[]) >>
  irule REAL_LET_TRANS >>
  qexists_tac `binary_ieee$largest (:52 # 11)` >> simp[]
QED

Triviality float_compare_with_infinity_bound:
  0 < (bound:real) ∧
  (∀number. float_value left = Float number ⇒ -bound < number ∧ number < bound) ∧
  (∀number. float_value right = Float number ⇒ -bound < number ∧ number < bound) ∧
  (value = λfp : ('a,'b) float.
    case float_value fp of
      Float number => number
    | Infinity => if fp.Sign = 1w then -bound else bound
    | NaN => 0) ⇒
  float_compare left right =
    if float_is_nan left ∨ float_is_nan right then UN
    else if value left = value right then EQ
    else if value left < value right then LT else GT
Proof
  strip_tac >>
  `-bound < bound` by (
    qpat_x_assum `0 < bound` mp_tac >> RealArith.REAL_ARITH_TAC) >>
  `(left.Sign = right.Sign) ⇔ ((left.Sign = 1w) ⇔ (right.Sign = 1w))` by
    blastLib.BBLAST_TAC >>
  namedCases_on `float_value left` ["left_number", "", ""] >>
  namedCases_on `float_value right` ["right_number", "", ""] >>
  gvs[float_is_nan_def, float_compare_def] >>
  TRY (Cases_on `left.Sign = 1w` >> gvs[]) >>
  TRY (Cases_on `right.Sign = 1w` >> gvs[]) >>
  rw[] >> gvs[] >>
  metis_tac[REAL_LT_IMP_NE, REAL_LT_ANTISYM]
QED

Triviality fp64_compare_order:
  float_compare left right =
    if float_is_nan left ∨ float_is_nan right then UN
    else if fp64_asl_value left = fp64_asl_value right then EQ
    else if fp64_asl_value left < fp64_asl_value right then LT else GT
Proof
  irule (float_compare_with_infinity_bound
    |> INST_TYPE [alpha |-> ``:52``, beta |-> ``:11``]
    |> Q.INST [`bound` |-> `2r pow 1000000`]) >>
  simp[fp64_asl_value_def, FUN_EQ_THM] >>
  metis_tac[fp64_value_bounds]
QED

Triviality fp_denorms_inactive:
  HaveAltFP () asl = {(Value F,asl)} ⇒
  FPProcessDenorms a b n fpcr asl = {(Value (),asl)}
Proof
  simp[sail2_concurrency_interfaceTheory.bind_def, FPProcessDenorms_def,
       sail2_monadic_combinatorsTheory.and_boolM_def] >>
  strip_tac >> gvs simple_monad
QED

Triviality fp_type_nan:
  (fp64_asl_type fp = FPType_SNaN ⇔ float_is_signalling fp) ∧
  (fp64_asl_type fp = FPType_SNaN ∨ fp64_asl_type fp = FPType_QNaN ⇔ float_is_nan fp)
Proof
  simp[fp64_asl_type_def, float_is_signalling_def] >> rw[] >> gvs[]
QED

val compare_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FPUnpack``, ``armv9_p3$FPProcessDenorms``, ``armv9_p3$FPProcessException``]
  I

val compare_step = Lib.with_flag (aslEvalLib.exec_compset, compare_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

val compare_flags = flags_word_def ::
  map (SIMP_CONV (srw_ss() ++ wordsLib.WORD_GROUND_ss) [bitstringTheory.v2w_thm])
  [``v2w [T;F;F;F] : word4``, ``v2w [F;T;T;F] : word4``,
   ``v2w [F;F;T;F] : word4``, ``v2w [F;F;T;T] : word4``]

Theorem fp_compare64:
  HaveAltFP () asl = {(Value F,asl)} ⇒
  FPCompare (x:word64) y signal_all <|FPCRType_bits := 0w|> asl =
    bindS
      (if (fp_compare 0w signal_all x y).exceptions = 0w then returnS ()
       else FPProcessException FPExc_InvalidOp <|FPCRType_bits := 0w|>)
      (λu. returnS (flags_word (fp_compare 0w signal_all x y).value)) asl
Proof
  strip_tac >>
  compare_step >> compare_step >> compare_step >>
  qabbrev_tac `left = fp64_to_float x` >>
  qabbrev_tac `right = fp64_to_float y` >>
  `left = fp64_to_float x ∧ right = fp64_to_float y` by simp[Abbr `left`, Abbr `right`] >>
  qpat_assum `HaveAltFP _ _ = _` (fn th =>
    MAP_EVERY (assume_tac o MATCH_MP fp_unpack64 o CONJ th o ASSUME)
      [``left = fp64_to_float x``, ``right = fp64_to_float y``]) >>
  compare_step >> compare_step >> compare_step >>
  compare_step >> compare_step >> compare_step >>
  rpt (qpat_x_assum `FPUnpack _ _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (qpat_x_assum `_ = fp64_to_float _` kall_tac) >>
  PURE_REWRITE_TAC [LET_THM, sail2_concurrency_interfaceTheory.bind_def] >>
  simp_tac bool_ss [CONJUNCT2 fp_type_nan] >>
  simp_tac bool_ss [CONJUNCT1 fp_type_nan] >>
  simp_tac (srw_ss()) [fp_compare_def, fp_unpack_def, fp_denorm_def,
    fp_result_def, fp64_compare_bits_def, fp64_compare_order] >>
  Cases_on `float_is_nan (fp64_to_float x) ∨ float_is_nan (fp64_to_float y)` >>
  fs[LET_THM, binary64ArithTheory.f64_is_signalling_def, fp_denorms_inactive] >>
  Cases_on `signal_all ∨ float_is_signalling (fp64_to_float x) ∨
    float_is_signalling (fp64_to_float y)` >>
  `((float_is_signalling (fp64_to_float x) ∨ float_is_signalling (fp64_to_float y)) ∨
      signal_all) =
    (signal_all ∨ float_is_signalling (fp64_to_float x) ∨ float_is_signalling (fp64_to_float y))`
    by decide_tac >>
  asm_rewrite_tac[] >>
  fs (compare_flags @ simple_monad) >>
  Cases_on `fp64_asl_value (fp64_to_float x) = fp64_asl_value (fp64_to_float y)` >>
  Cases_on `fp64_asl_value (fp64_to_float x) < fp64_asl_value (fp64_to_float y)` >>
  fs (compare_flags @ simple_monad @ [fp_denorms_inactive])
QED

Triviality access0_word1:
  (vec_of_bits [access_vec_dec w 0] : word1) = (w:word1)
Proof
  `w = 0w ∨ w = 1w` by blastLib.BBLAST_TAC >>
  pop_assum strip_assume_tac >>
  asm_simp_tac bool_ss (bitstringTheory.v2w_T :: bitstringTheory.v2w_F :: map EVAL
    [``(vec_of_bits [access_vec_dec (0w:word1) 0] : word1)``,
     ``(vec_of_bits [access_vec_dec (1w:word1) 0] : word1)``])
QED

Theorem access_parity:
  ((vec_of_bits [integer_access z 0] : word1) = 1w) ⇔ ODD (Num (ABS z))
Proof
  simp[armv9_p1Theory.integer_access_def, access0_word1,
    SIMP_RULE (srw_ss() ++ intReduce.INT_REDUCE_ss) []
      (INST_TYPE [alpha |-> ``:1``] integer_subrange_word)] >>
  `∀w:word1. -w = w` by (gen_tac >> blastLib.BBLAST_TAC) >>
  Cases_on `z` using integerTheory.INT_NUM_CASES >>
  asm_simp_tac (srw_ss()) [integer_wordTheory.i2w_def,
       wordsTheory.n2w_11, wordsTheory.dimword_def,
       arithmeticTheory.MOD_2, arithmeticTheory.ODD_EVEN] >>
  Cases_on `EVEN n` >> simp[]
QED

Theorem unpack_explicit:
  FPUnpack__1 (x:word64) control T = FPUnpack x control
Proof
  REWRITE_TAC [FPUnpack_def, FPUnpack__1_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> REFL_TAC
QED
