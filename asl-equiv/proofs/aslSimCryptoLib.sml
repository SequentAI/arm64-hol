structure aslSimCryptoLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory arm64IsaTheory aslStepTheory aslLemmasTheory
open aslMemLemmasTheory aslSimCryptoLemmasTheory

val _ = aslEvalLib.exec_compset := aslMemLib.mem_cmp

val STEP_TAC : tactic = fn (asms, g) =>
  if is_exists g then aslEvalLib.EXEC_STEP_TAC (asms, g) else ALL_TAC (asms, g)

val START_CRYPTO_TAC =
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_all asl_next_decode, drule_all asl_next_decode_full] >>
  disch_then SUBST1_TAC >>
  imp_res_tac crypto_vreg_read >>
  imp_res_tac crypto_vreg_read32 >>
  TRY (`((34 >< 34) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) @@
        ((27 >< 27) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) ≠ (3w:word2)`
       by (irule no_host_guard >>
           fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def])) >>
  gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
  qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
  strip_assume_tac crypto_reg_bound >>
  Cases_on `ARB:bool`

val NORMALIZE_VREG_TAC =
  simp[Num_ABS_31_w2n, vreg_index_cond, listTheory.LENGTH_LUPDATE,
       LUPDATE_LUPDATE_same, combinTheory.I_THM, integer_wordTheory.i2w_pos]

val FINISH_VREG_TAC =
  TRY (irule_at (Pos hd) EQ_REFL) >>
  simp_tac bool_ss [crypto_advance_ok, crypto_advance_full] >>
  asm_rewrite_tac [] >>
  irule crypto_advance_rel >>
  asm_rewrite_tac []

val get_vec = EVAL ``functional_storage.get_vec v n``

fun CRYPTO_VALUE_TAC ths =
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    (get_vec :: crypto_write128 :: wordsTheory.w2w_w2w :: wordsTheory.w2w_id ::
     wordsTheory.WORD_ALL_BITS :: wordsTheory.WORD_NOT_0 ::
     wordsTheory.WORD_AND_CLAUSES :: wordsTheory.WORD_OR_CLAUSES ::
     wordsTheory.WORD_XOR_CLAUSES :: ths)

val VREG_VALUE_TAC = CONV_TAC (DEPTH_CONV aslMemLib.VREG_WRITE_CONV)

end
