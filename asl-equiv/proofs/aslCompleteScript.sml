(* Per-encoding reverse completeness for the Armv9.4-A profile. *)
Theory aslComplete
Ancestors aslStep arm64Isa arm64Asl
Libs aslEvalLib intLib wordsLib

Definition asl_complete_word_def:
  asl_complete_word (w:word32) ⇔
    ∀s asl asl'.
      state_rel s asl ∧ arm64_asl_full asl ∧ s.pc && 3w = 0w ∧
      access_ok functional_storage Execute 4 s s.pc ∧
      fetch functional_storage s = w ∧
      (Value (), asl') ∈ arm64_asl_next asl ⇒
      IS_SOME (decode armv9_4 w) ∧
      ∀s'. step armv9_4 s = Next s' ⇒ state_rel s' asl'
End

Theorem asl_complete_iff:
  asl_complete ⇔ ∀w. asl_complete_word w
Proof
  metis_tac[asl_complete_def, asl_complete_word_def]
QED

(* The full-profile simulation gives the outcome needed by reverse
   completeness whenever the executable model takes a successful step. *)
Definition asl_sim_full_def:
  asl_sim_full i ⇔
    ∀s s' asl.
      state_rel s asl ∧ arm64_asl_full asl ∧ s.pc && 3w = 0w ∧
      encode i = SOME (fetch functional_storage s) ∧
      execute_with functional_storage i s = Next s' ⇒
      ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧ state_rel s' asl'
End

Theorem asl_complete_word_of_sim:
  decode armv9_4 w = SOME i ∧ asl_sim_full i ⇒ asl_complete_word w
Proof
  rw[asl_complete_word_def, step_def, step_with_def] >>
  fs[asl_sim_full_def] >>
  imp_res_tac encode_of_decode >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[]
QED

Triviality seq_no_value:
  (∀s'. (Value (), s') ∉ m s) ⇒ (Value v, t) ∉ seqS m k s
Proof
  strip_tac >> CCONTR_TAC >> pop_assum mp_tac >>
  simp[sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def,
       pred_setTheory.IN_BIGUNION, pred_setTheory.IN_IMAGE, PULL_EXISTS] >>
  rpt strip_tac >>
  PairCases_on `x` >> Cases_on `x0` >> gvs[]
QED

Theorem asl_complete_word_of_no_value:
  (∀pc asl asl'.
     arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ⇒
     (Value (), asl') ∉ DecodeA64 pc w asl) ⇒
  asl_complete_word w
Proof
  strip_tac >> rewrite_tac[asl_complete_word_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac asl_next_decode_full >>
  qpat_x_assum `arm64_asl_next _ = _`
    (fn th => rule_assum_tac (PURE_ONCE_REWRITE_RULE [th])) >>
  qpat_x_assum `fetch _ _ = _`
    (fn th => rule_assum_tac (PURE_ONCE_REWRITE_RULE [th])) >>
  qmatch_asmsub_abbrev_tac `seqS (DecodeA64 pc w) k prepared` >>
  `arm64_asl_full prepared ∧ SEE_ref.read_from prepared.regstate = -1` by
    fs (Abbr`prepared` :: armv9_typesTheory.SEE_ref_def :: aslEvalLib.rel_simps) >>
  `∀t. (Value (), t) ∉ DecodeA64 pc w prepared` by metis_tac[] >>
  metis_tac[seq_no_value]
QED

Triviality decode_reserved_no_value:
  (Value (), asl') ∉ DecodeA64_Reserved pc w asl
Proof
  simp[armv9_p32Theory.DecodeA64_Reserved_def,
       armv9_p31Theory.decode_udf_perm_undef_aarch64_instrs_udf_def,
       sail2_monadic_combinatorsTheory.and_boolM_def,
       sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.updateS_def,
       sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.throwS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
       COND_RAND, COND_RATOR] >>
  rpt (IF_CASES_TAC >> simp[])
QED

Theorem asl_complete_top_unallocated:
  ∀w. ((28 >< 25) w : word4) ∈ {0w; 1w; 2w; 3w} ⇒ asl_complete_word w
Proof
  rpt strip_tac >> irule asl_complete_word_of_no_value >>
  gvs[armv9_p32Theory.DecodeA64_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def,
      sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM,
      armv9_p32Theory.DecodeA64_SME_def, armv9_p32Theory.DecodeA64_SVE_def,
      armv9_p32Theory.DecodeA64_Unallocated1_def,
      armv9_p32Theory.DecodeA64_Unallocated2_def,
      sail2_state_monadTheory.throwS_def, decode_reserved_no_value] >>
  `((31 >< 31) w : word1) = 0w ∨ ((31 >< 31) w : word1) = 1w` by
    blastLib.BBLAST_TAC >>
  gvs[armv9_p32Theory.DecodeA64_SME_def, sail2_state_monadTheory.throwS_def,
      decode_reserved_no_value]
QED
