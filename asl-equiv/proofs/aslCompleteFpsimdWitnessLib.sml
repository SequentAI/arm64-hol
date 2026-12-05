structure aslCompleteFpsimdWitnessLib =
struct

open HolKernel boolLib bossLib
open aslCompleteFpsimdWitnessTheory aslDecodeNonVacuityTheory aslNonVacuityTheory

val witness_rules =
  [fpsimd_witness_def, fpsimd_witness_state_def, decode_witness_def, asl_witness_def,
   witness_z_def, witness_pstate_def, witness_x64_def]

(* The exported equation for realPowInteger has an unproved termination hypothesis. *)
val no_power = [``lem_num$realPowInteger``]

(* Keep lane updates compact while computing the result and exception cases. *)
fun keep_inserts cmp =
  computeLib.scrub_const cmp ``words$bit_field_insert``
  |> (fn c => computeLib.scrub_const c ``update_subrange_vec_dec``)
  |> computeLib.add_thms [sail2_operators_mwordsTheory.update_subrange_vec_dec_def]

val early = aslEvalLib.exec_cmp_with no_power
  (computeLib.add_thms witness_rules o keep_inserts)

val floating_extensions =
  (computeLib.add_thms (witness_rules @ [lem_numTheory.realFromFrac_def,
   arm64IsaTheory.condition_holds_def,
   realTheory.REAL_MUL_LZERO, realTheory.REAL_DIV_LZERO,
   intrealTheory.real_of_int_num, intrealTheory.INT_FLOOR_compute,
   realTheory.REAL_LT_REFL, realTheory.REAL_LE_REFL, realTheory.REAL_ADD_LID,
   realTheory.REAL_ADD_RID, realTheory.REAL_SUB_RZERO,
   integer_wordTheory.word_0_w2i, fpsimd_rounding_threshold,
   realTheory.REAL_INV_1]) o keep_inserts)

val late = aslEvalLib.exec_cmp_with no_power floating_extensions
val lane_cmp = aslEvalLib.exec_cmp_with no_power
  (floating_extensions o (fn c => computeLib.scrub_const c ``foreachM``))

val expand_lane = FIRST_CONV (map REWR_CONV (CONJUNCTS (SPEC_ALL aslLemmasTheory.foreachM_rw)))
fun next_lane t =
  if is_comb t then (expand_lane ORELSEC RATOR_CONV next_lane ORELSEC RAND_CONV next_lane) t
  else NO_CONV t

fun eval_lane cmp = CONV_TAC (LAND_CONV
  (TRY_CONV next_lane THENC computeLib.WEAK_CBV_CONV cmp))

val eval_fp16 = eval_lane lane_cmp

fun eval_lanes_with excluded rules =
  eval_lane (aslEvalLib.exec_cmp_with (excluded @ no_power)
    (floating_extensions o computeLib.add_thms rules o
     (fn c => computeLib.scrub_const c ``foreachM``)))

val normalize_witness = CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV
  (SIMP_CONV (srw_ss()) witness_rules))))

val eval_early = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV early))
val eval_fpsimd = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV late))

val simplify_rules =
  [LET_THM, fpsimd_is_zero_word, fpsimd_rounding_threshold, lem_numTheory.realFromFrac_def,
   realTheory.REAL_MUL_LZERO, realTheory.REAL_SUB_RZERO,
   intrealTheory.real_of_int_num, intrealTheory.INT_FLOOR_compute,
   pairTheory.FST, pairTheory.SND, pairTheory.pair_case_def,
   realTheory.REAL_DIV_LZERO,
   sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.UNION_EMPTY]
val simplify_fpsimd = simp_tac (srw_ss() ++ realSimps.REAL_REDUCE_ss) simplify_rules

fun split_write_choice (asms,g) =
  let
    val result = rand (lhs g)
    val branch = rator result
    val (condition,_,_) = boolSyntax.dest_cond branch
    val guard_conv = RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (EQT_INTRO (ASSUME condition)))))
    val neg_conv = RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (EQF_INTRO (ASSUME (mk_neg condition))))))
    fun select conv = CONV_TAC (LAND_CONV (RAND_CONV (RATOR_CONV
      (conv THENC FIRST_CONV (map REWR_CONV (CONJUNCTS (SPEC_ALL COND_CLAUSES)))))))
  in
    if aconv condition ``ARB:bool`` then
      (ASM_CASES_TAC condition >| [select guard_conv, select neg_conv]) (asms,g)
    else NO_TAC (asms,g)
  end

val simplify_result = REFL_TAC ORELSE split_write_choice ORELSE simplify_fpsimd

fun image_value_goal (asms,g) =
  let val done = mk_eq (rand g, ``{Value () : (unit, exception) state_result}``)
  in SUBGOAL_THEN done (fn th => simp_tac bool_ss [th, pred_setTheory.IN_SING]) (asms,g) end

fun prepare_witness value =
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac value >>
  image_value_goal

val enable_features = simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq]


fun prepare_witness_set_for value =
  simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  strip_tac >> pop_assum SUBST_ALL_TAC >>
  prepare_witness value

val prepare_witness_set = prepare_witness_set_for `0w:word128`
val witness_step = eval_fpsimd >> simplify_result
val witness_lane = eval_fp16 >> simplify_result

end
