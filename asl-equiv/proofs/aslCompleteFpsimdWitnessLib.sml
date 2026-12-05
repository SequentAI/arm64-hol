structure aslCompleteFpsimdWitnessLib =
struct

open HolKernel boolLib bossLib
open aslCompleteFpsimdWitnessTheory aslDecodeNonVacuityTheory aslNonVacuityTheory

val witness_rules =
  [fpsimd_witness_def, fpsimd_witness_state_def, decode_witness_def, asl_witness_def,
   witness_z_def, witness_pstate_def, witness_x64_def]

val early = aslEvalLib.exec_cmp_with [] (computeLib.add_thms witness_rules)

val late = aslEvalLib.exec_cmp_with [``lem_num$realPowInteger``] (computeLib.add_thms
  (witness_rules @ [lem_numTheory.realFromFrac_def,
   realTheory.REAL_MUL_LZERO, realTheory.REAL_DIV_LZERO,
   intrealTheory.real_of_int_num, intrealTheory.INT_FLOOR_compute,
   realTheory.REAL_LT_REFL, realTheory.REAL_LE_REFL, realTheory.REAL_ADD_LID,
   realTheory.REAL_ADD_RID]))

val eval_early = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV early))
val eval_fpsimd = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV late))

val simplify_fpsimd = simp_tac (srw_ss())
  [LET_THM, fpsimd_is_zero_word, lem_numTheory.realFromFrac_def,
   realTheory.REAL_DIV_LZERO,
   sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.UNION_EMPTY]

end
