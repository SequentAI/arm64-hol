structure aslSimFpWriteLib :> sig
  val ASL_SCALAR_FP_WRITE_TAC : Abbrev.tactic
end =
struct

open HolKernel boolLib bossLib
open aslSimFpWriteTheory aslFpStatusTheory arm64FpTheory

val conversion_simps = [sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.bindS_def,
  sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.state_result_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.UNION_EMPTY,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
  pairTheory.pair_case_thm, LET_THM]

val writeback_simps = [sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.read_regS_def,
  sail2_state_monadTheory.readS_def, armv9_typesTheory.BranchTaken_ref_def,
  combinTheory.UPDATE_EQ] @ conversion_simps

fun write_rule select =
  DISCH_ALL (SIMP_RULE (srw_ss()) writeback_simps
    (select (UNDISCH asl_scalar_fp_write)))

fun finish_write pattern th (asms, g) =
  let
    val (subst, tys) = match_term pattern (find_term (can (match_term pattern)) g)
    val write = INST subst (INST_TYPE tys th)
  in
    (mp_tac write >> asm_simp_tac (srw_ss()) [] >>
     disch_then (qx_choose_then `out` strip_assume_tac) >>
     qexists_tac `out` >> asm_rewrite_tac[]) (asms, g)
  end

val write_pattern = ``Elem_set (0w:'a word) 0 64 (value:word64)
  (fpsr_sticky bits (asl with regstate := asl.regstate with <|
    bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
    int_reg := asl.regstate.int_reg⦇"SEE" ↦ seen⦈|>))``

val write128_pattern = inst [alpha |-> ``:128``] write_pattern
val write128 = finish_write write128_pattern (write_rule CONJUNCT1)
val write64 = finish_write (inst [alpha |-> ``:64``] write_pattern)
  (write_rule CONJUNCT2)

val ASL_SCALAR_FP_WRITE_TAC =
  PURE_REWRITE_TAC [ETA_THM, combinTheory.UPDATE_EQ] >>
  simp_tac (srw_ss())
    (fp_merge64_def :: wordsTheory.word_bit_0 :: wordsTheory.EXTRACT_ALL_BITS ::
     writeback_simps) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  PURE_REWRITE_TAC [combinTheory.UPDATE_EQ] >>
  (fn (asms,g) =>
    if can (find_term (can (match_term write128_pattern))) g
    then write128 (asms,g) else write64 (asms,g))

end
