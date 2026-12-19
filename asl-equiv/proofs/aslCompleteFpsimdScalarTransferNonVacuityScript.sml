Theory aslCompleteFpsimdScalarTransferNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdScalarPending aslSimScalar intreal
Libs aslCompleteFpsimdWitnessLib aslMemLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_scalar_transfer_witnesses_1:
  w ∈ {0x1ee60000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_2:
  w ∈ {0x1ee70000w; 0x9ee60000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_3:
  w ∈ {0x9ee70000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_4:
  w ∈ {0x1e188000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_5:
  w ∈ {0x1e198000w; 0x1e028000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_6:
  w ∈ {0x1e038000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED
val eval_before_fmov = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV
  (aslEvalLib.exec_cmp_with (``VFPExpandImm`` :: no_power)
    (computeLib.add_thms witness_rules o keep_inserts))))


val expand_literal = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV
  (aslEvalLib.exec_cmp_with no_power
    (floating_extensions o
     (fn c => computeLib.scrub_const c aslMemLib.replicate_bits_tm
      |> computeLib.add_conv (aslMemLib.replicate_bits_tm, 2, aslMemLib.REPLICATE_BITS_CONV))))))

Triviality vfp_expand_zero:
  VFPExpandImm 0w 16 a = {(Value (0x4000w:word16),a)}
Proof
  PURE_ONCE_REWRITE_TAC [armv9_p4Theory.VFPExpandImm_def] >>
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [LET_THM] >>
  expand_literal >> simplify_fpsimd
QED

Theorem asl_fpsimd_scalar_transfer_witnesses_7:
  w ∈ {0x1ee01000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_before_fmov >> enable_features >>
  PURE_REWRITE_TAC [vfp_expand_zero] >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Triviality modeled_transfer_witness:
  encode (SimdTransfer opn 0w 0w) = SOME w ∧
  (∃s'. execute_with functional_storage (SimdTransfer opn 0w 0w)
          (fpsimd_witness_state w 0w) = Next s') ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  qabbrev_tac `s : arm64_state = fpsimd_witness_state w 0w` >>
  qabbrev_tac `a = fpsimd_witness w 0w` >>
  `state_rel s a ∧ arm64_asl_full a` by
    simp[Abbr`s`, Abbr`a`, fpsimd_witness_config] >>
  `s.pc && 3w = 0w ∧ access_ok functional_storage Execute 4 s s.pc` by
    (unabbrev_all_tac >> EVAL_TAC) >>
  `fetch functional_storage s = w` by
    (unabbrev_all_tac >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  mp_tac (Q.INST [`d` |-> `0w`, `n` |-> `0w`] asl_sim_simd_transfer_both) >>
  simp_tac bool_ss [asl_sim_both_def, asl_sim_full_def] >>
  disch_then (mp_tac o Q.SPECL [`s`, `s'`, `a`] o CONJUNCT2) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  qexistsl_tac [`s`, `a`, `t`] >>
  asm_simp_tac bool_ss [pred_setTheory.IN_SING]
QED

Theorem asl_fpsimd_modeled_transfer_witnesses:
  w ∈ {0x1e270000w; 0x9eae0000w; 0x9eaf0000w} ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  (simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
   strip_tac >> pop_assum SUBST_ALL_TAC >> irule modeled_transfer_witness
   >| [qexists_tac `FmovToS`, qexists_tac `FmovHighToX`, qexists_tac `FmovXToHigh`]) >>
  EVAL_TAC >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM boolTheory.ETA_AX))) >>
  simp[]
QED
