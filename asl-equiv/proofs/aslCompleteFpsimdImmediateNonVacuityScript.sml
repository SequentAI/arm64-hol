Theory aslCompleteFpsimdImmediateNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdRestPending aslCompleteFpsimdDecode aslCompleteCommon
Libs aslCompleteFpsimdWitnessLib aslCompleteFpsimdLib aslCompleteLib aslMemLib dep_rewrite

open aslStepTheory aslCompleteLib aslCompleteFpsimdLib aslCompleteFpsimdWitnessLib

val fp16_fmov = ``(w:word32) && 0xbff8fc00w = 0x0f00fc00w``
val reduce_fmov = reduce_dispatch_tac 12 match_dispatch_clause (K ALL_CONV) lhs fp16_fmov
val fmov_call =
  ``decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
    (slice (w:word32) 0 5) (slice w 5 1) (slice w 6 1) (slice w 7 1)
    (slice w 8 1) (slice w 9 1) (slice w 16 1) (slice w 17 1) (slice w 18 1) (slice w 30 1)
    (a with regstate := SEE_ref.write_to 405 a.regstate)``

Triviality fp16_fmov_dispatch:
  ^fp16_fmov ∧
  (SEE_ref.read_from a.regstate = -1 ∨ SEE_ref.read_from a.regstate = 339) ⇒
  DecodeA64_DataProcFPSIMD pc w a =
    if SEE_ref.read_from a.regstate = -1 then
      {(Ex (Throw (Error_See "asimdimm")), a with regstate := SEE_ref.write_to 339 a.regstate)}
    else ^fmov_call
Proof
  strip_tac >>
  PURE_ONCE_REWRITE_TAC [armv9_p31Theory.DecodeA64_DataProcFPSIMD_def] >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  reduce_fmov >> reduce_fmov >> reduce_fmov >> reduce_fmov >>
  resolve_see_tests >> resolve_see_tests >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [LET_THM] >>
  simp_tac bool_ss [slice_word (19,4), EVAL ``(0w:word4) = 0w``] >>
  (fn (asms,g) =>
    let val immh = word_implies (word_facts asms) ``(w2w ((w:word32) >>> 19):word4) = 0w``
    in PURE_ONCE_REWRITE_TAC [immh] (asms,g) end) >>
  CONV_TAC (LAND_CONV aslEvalLib.EXEC) >>
  simp_tac (srw_ss())
    [LET_THM, armv9_typesTheory.SEE_ref_def, sail2_state_monadTheory.throwS_def]
QED

val zero_slices = map (fn (pos,width) =>
  let val start = intSyntax.term_of_int (Arbint.fromInt pos)
      val len = intSyntax.term_of_int (Arbint.fromInt width)
      val ty = fcpSyntax.mk_int_numeric_type width
      val eq = inst [alpha |-> ty] ``(slice (0x0f00fc00w:word32) ^start ^len : α word) = 0w``
  in Q.prove (`^eq`,
     simp_tac bool_ss [slice_word (pos,width)] >> blastLib.BBLAST_TAC)
  end) [(0,5),(5,1),(6,1),(7,1),(8,1),(9,1),(16,1),(17,1),(18,1),(30,1)]

val eval_movi =
  CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV
    (aslEvalLib.exec_cmp_with no_power
      (floating_extensions o
       (fn c => computeLib.scrub_const c aslMemLib.replicate_bits_tm
        |> computeLib.add_conv (aslMemLib.replicate_bits_tm, 2, aslMemLib.REPLICATE_BITS_CONV))))))

Triviality fp16_fmov_retry_value:
  Value () ∈ IMAGE FST
    (DecodeA64_DataProcFPSIMD (w2ui (PC_ref.read_from (fpsimd_witness 0x0f00fc00w 0w).regstate))
      0x0f00fc00w ((fpsimd_witness 0x0f00fc00w 0w) with regstate :=
        SEE_ref.write_to 339 (fpsimd_witness 0x0f00fc00w 0w).regstate))
Proof
  image_value_goal >>
  qabbrev_tac `a = fpsimd_witness 0x0f00fc00w 0w` >>
  `SEE_ref.read_from (a with regstate := SEE_ref.write_to 339 a.regstate).regstate = 339` by
    simp[armv9_typesTheory.SEE_ref_def, combinTheory.APPLY_UPDATE_THM] >>
  DEP_REWRITE_TAC [fp16_fmov_dispatch] >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [] >>
  conj_tac >- EVAL_TAC >>
  simp_tac bool_ss [Abbr`a`] >>
  normalize_witness >> enable_features >>
  PURE_REWRITE_TAC [armv9_p26Theory.decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi_def] >>
  simp_tac bool_ss (LET_THM :: EVAL ``(0w:word1) = 0w`` :: zero_slices) >>
  eval_movi >> simplify_result >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_immediate_retry_witness:
  asl_fpsimd_immediate_fp_pending 0x0f00fc00w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0f00fc00w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_execute_witness_step >>
  qexists_tac `0w:word128` >>
  qabbrev_tac `a = fpsimd_witness 0x0f00fc00w 0w` >>
  qabbrev_tac `z = a with regstate := SEE_ref.write_to 339 a.regstate` >>
  `arm64_asl_full a ∧ arm64_asl_full z ∧ SEE_ref.read_from a.regstate = -1` by
    metis_tac[fpsimd_witness_config, full_write_see, Abbr`a`, Abbr`z`] >>
  `PC_ref.read_from z.regstate = PC_ref.read_from a.regstate` by
    simp[Abbr`z`, armv9_typesTheory.PC_ref_def, armv9_typesTheory.SEE_ref_def] >>
  qabbrev_tac `pc = w2ui (PC_ref.read_from a.regstate)` >>
  `DecodeA64 pc 0x0f00fc00w = DecodeA64_DataProcFPSIMD pc 0x0f00fc00w` by
    (irule asl_dispatch_fpsimd >> EVAL_TAC) >>
  `arm64_asl_config a ∧ arm64_asl_config z` by fs[arm64_asl_full_def] >>
  `DecodeA64_DataProcFPSIMD pc 0x0f00fc00w a =
    {(Ex (Throw (Error_See "asimdimm")),z)}` by
    (rw[Abbr`z`] >> DEP_REWRITE_TAC [fp16_fmov_dispatch] >>
     asm_simp_tac bool_ss [] >> EVAL_TAC) >>
  `ExecuteA64 0x0f00fc00w z = DecodeA64_DataProcFPSIMD pc 0x0f00fc00w z` by
    (asm_simp_tac bool_ss [asl_execute_decode_config] >> fs[Abbr`pc`]) >>
  mp_tac fp16_fmov_retry_value >>
  simp_tac bool_ss [pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD, pairTheory.FST] >>
  strip_tac >>
  `(Value (),p_2) ∈ ExecuteA64 0x0f00fc00w z` by
    fs[Abbr`a`, Abbr`z`, Abbr`pc`] >>
  `(Ex (Throw (Error_See "asimdimm")),z) ∈ DecodeA64
       (w2ui (PC_ref.read_from a.regstate)) 0x0f00fc00w a` by
    fs[Abbr`pc`] >>
  simp_tac bool_ss [pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD, pairTheory.FST] >>
  qexists_tac `p_2` >>
  irule asl_execute_of_see_retry_value >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qexistsl_tac [`Error_See "asimdimm"`, `z`] >>
  asm_simp_tac bool_ss [EVAL ``IsSEE (Error_See "asimdimm")``]
QED
