Theory aslCompleteLoadStoreMops
Ancestors aslCompleteBranchEffects aslCompleteLoadStoreDecode aslCompleteLoadStoreFeatures aslStep
Libs aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib

Definition asl_load_store_mops_pending_def:
  asl_load_store_mops_pending (w:word32) ⇔
    w && 0xfb200c00w = 0x19000400w ∧
    (w2w w : word5) ≠ 31w ∧ (w2w (w >>> 5) : word5) ≠ 31w ∧
    (w2w w : word5) ≠ w2w (w >>> 5) ∧
    (w2w w : word5) ≠ w2w (w >>> 16) ∧
    (w2w (w >>> 5) : word5) ≠ w2w (w >>> 16) ∧
    (if (w2w (w >>> 22) : word2) = 3w then
       ¬word_bit 26 w ∧ (w2w (w >>> 14) : word2) ≠ 3w
     else (w2w (w >>> 16) : word5) ≠ 31w)
End

Definition mops_copy_see_def:
  mops_copy_see (w:word32) =
    (if word_bit 26 w then (153:int) else 169) +
    &EL (w2n ((15 >< 12) w : word4)) [0;12;3;7;11;15;6;10;2;14;5;9;1;13;4;8]
End

Triviality mops_copy_see_bounds:
  153 ≤ mops_copy_see w ∧ mops_copy_see w ≤ 184
Proof
  wordsLib.Cases_on_word_value `((15 >< 12) w : word4)` >>
  Cases_on `word_bit 26 w` >>
  simp[mops_copy_see_def] >> EVAL_TAC
QED

val check_simps =
  [sail2_concurrency_interfaceTheory.bind_def,
   sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
   sail2_monadic_combinatorsTheory.or_boolM_def,
   sail2_monadic_combinatorsTheory.and_boolM_def,
   armv9_p1Theory.EL0_def, armv9_p1Theory.EL1_def] @ exception_simps

val hcx_feature = hd (absent_feature_simps [``FEAT_HCX``])
val have_el3 = EVAL ``HaveEL EL3``

Triviality hcrx_enabled:
  arm64_asl_full a ⇒ ∃enabled. IsHCRXEL2Enabled () a = {(Value enabled,a)}
Proof
  strip_tac >>
  Cases_on `get_SCR_EL3_Type_HXEn (SCR_EL3_ref.read_from a.regstate) = 0w` >>
  asm_simp_tac bool_ss
    (armv9_p3Theory.IsHCRXEL2Enabled_def :: armv9_p3Theory.HaveFeatHCX_def ::
     asl_load_store_feature_read :: full_el2_enabled ::
     have_el3 :: hcx_feature :: check_simps) >>
  simp[]
QED

Triviality invalid_copy_registers:
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧
  (w2w (w >>> 22) : word2) ≠ 3w ∧ ¬asl_load_store_mops_pending w ⇒
  ((w2w w : word5) = 31w ∨ (w2w (w >>> 5) : word5) = 31w ∨
   (w2w (w >>> 16) : word5) = 31w ∨ (w2w w : word5) = w2w (w >>> 5) ∨
   (w2w w : word5) = w2w (w >>> 16) ∨ (w2w (w >>> 5) : word5) = w2w (w >>> 16))
Proof
  simp[asl_load_store_mops_pending_def] >> blastLib.BBLAST_TAC
QED

Triviality malformed_set:
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧
  (w2w (w >>> 22) : word2) = 3w ∧ ¬word_bit 26 w ∧
  ¬asl_load_store_mops_pending w ⇒
  ((w2w (w >>> 14) : word2) = 3w ∨
   (w2w w : word5) = 31w ∨ (w2w (w >>> 5) : word5) = 31w ∨
   (w2w w : word5) = w2w (w >>> 5) ∨ (w2w w : word5) = w2w (w >>> 16) ∨
   (w2w (w >>> 5) : word5) = w2w (w >>> 16))
Proof
  simp[asl_load_store_mops_pending_def] >> blastLib.BBLAST_TAC
QED

Triviality check_mops_outcomes:
  arm64_asl_full a ⇒
  CheckMOPSEnabled () a = {(Value (),a)} ∨
  CheckMOPSEnabled () a = {(Ex (Throw (Error_Undefined ())),a)}
Proof
  strip_tac >>
  drule_then strip_assume_tac hcrx_enabled >>
  `(PSTATE_ref.read_from a.regstate).ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  `get_HCR_EL2_Type_E2H (HCR_EL2_ref.read_from a.regstate) = 0w` by
    (fs (arm64_asl_full_def :: armv9_typesTheory.HCR_EL2_ref_def ::
         armv9_p1Theory.get_HCR_EL2_Type_E2H_def :: aslCompleteLib.dispatch_slice_simps) >>
     qpat_x_assum `¬word_bit 34 _` mp_tac >> blastLib.BBLAST_TAC) >>
  Cases_on `enabled` >>
  Cases_on `get_HCRX_EL2_Type_MSCEn (HCRX_EL2_ref.read_from a.regstate) = 0w` >>
  Cases_on `get_SCTLR_EL1_Type_MSCEn (SCTLR_EL1_ref.read_from a.regstate) = 0w` >>
  Cases_on `get_HCR_EL2_Type_TGE (HCR_EL2_ref.read_from a.regstate) = 0w` >>
  asm_simp_tac bool_ss
    (armv9_p5Theory.CheckMOPSEnabled_def ::
     full_el2_enabled :: full_is_not_host :: OR_CLAUSES :: check_simps)
QED

val mops_group = ``(w:word32) && 0x3b200c00w = 0x19000400w``
val reduce_mops_tac = reduce_load_store_tac result_set mops_group
val copy_slices = map aslCompleteLib.slice_word [(0,5),(5,5),(12,4),(16,5),(22,2),(30,2)]
val mops_feature = hd (absent_feature_simps [``FEAT_MOPS``])

Triviality mops_stage_cases:
  (if (stage_bits:word2) = 0w then returnS MOPSStage_Prologue
   else if stage_bits = 1w then returnS MOPSStage_Main
   else if stage_bits = 2w then returnS MOPSStage_Epilogue
   else throwS e) =
  if stage_bits = 3w then throwS e
  else returnS (if stage_bits = 0w then MOPSStage_Prologue
                else if stage_bits = 1w then MOPSStage_Main else MOPSStage_Epilogue)
Proof
  wordsLib.Cases_on_word_value `stage_bits:word2` >> simp[]
QED

val mops_simps =
  [armv9_p4Theory.HaveFeatMOPS_def, asl_load_store_feature_read, mops_feature,
   armv9_p1Theory.undefined_MOPSStage_def, undefined_overrideTheory.internal_pick1_def,
   sail2_state_monadTheory.assert_expS_def, mops_stage_cases, LET_THM]

fun selected_decoder select g =
  let val {Thy,Name,...} = dest_thy_const (fst (strip_comb (select g)))
  in DB.fetch Thy (Name ^ "_def") end

val copy_guard_tests =
  List.concat (map (fn major => List.tabulate (16, fn slot =>
    let val opc = wordsSyntax.mk_n2w (numSyntax.term_of_int (4 * slot + 1), ``:6``)
    in ``(29 >< 24) (w:word32) = ^major ∧ ((21 >< 21) w : word1) = 0w ∧ (15 >< 10) w = ^opc`` end))
    [``29w:word6``, ``25w:word6``])

val exhausted_copies = aslCompleteLib.word_implies (mops_group :: map mk_neg copy_guard_tests) F

fun exclude_shadowed_tac (asms,g) =
  case total aslCompleteLib.dispatch_number g of
    SOME n => if 153 <= n andalso n <= 184 then ALL_TAC (asms,g)
              else CONTR_TAC exhausted_copies (asms,g)
  | NONE => CONTR_TAC exhausted_copies (asms,g)

fun assume_prepared_full select (asms,g) =
  let val preservation = PART_MATCH (rand o snd o dest_imp)
                           aslCompleteCommonTheory.full_write_see (rand (select g))
  in drule_then assume_tac preservation (asms,g) end

fun decode_copy_tac select (asms,g) =
  asm_simp_tac bool_ss
    (selected_decoder select g :: wordsTheory.SHIFT_ZERO :: copy_slices @ mops_simps @ check_simps) (asms,g)

fun left_assoc_disj term =
  let val parts = strip_disj term
  in List.foldl (fn (right,left) => mk_disj (left,right)) (hd parts) (tl parts) end

val overlap_copy = left_assoc_disj
  ``(&w2n (w2w ((w:word32) >>> 16) : word5):int) = &w2n (w2w (w >>> 5) : word5) ∨
    (&w2n (w2w (w >>> 16) : word5):int) = &w2n (w2w w : word5) ∨
    (&w2n (w2w (w >>> 5) : word5):int) = &w2n (w2w w : word5) ∨
    (&w2n (w2w w : word5):int) = 31 ∨
    (&w2n (w2w (w >>> 16) : word5):int) = 31 ∨
    (&w2n (w2w (w >>> 5) : word5):int) = 31``

Triviality reject_copy_overlap:
  ¬asl_load_store_mops_pending w ∧
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) ≠ 3w ⇒
  ^overlap_copy
Proof
  rpt strip_tac >>
  drule_all_then mp_tac invalid_copy_registers >>
  simp[integerTheory.INT_INJ, wordsTheory.w2n_11, aslLemmasTheory.w2n_eq_n2w] >>
  blastLib.BBLAST_TAC
QED

val reject_overlap = EVAL ``ConstrainUnpredictable Unpredictable_MOPSOVERLAP31 a``
val constraint_case = TypeBase.case_def_of ``:Constraint``

val see_ss = srw_ss() ++ intSimps.INT_REDUCE_ss
val copy_low_bits = ``(15 >< 10) (w:word32) : word6``

fun copy_index guard no =
  let val bit = if no <= 168 then ``word_bit 26 (w:word32)``
                else ``¬word_bit 26 (w:word32)``
      val low_test = List.find (fn t => is_eq t andalso aconv (lhs t) copy_low_bits) (strip_conj guard)
                     |> valOf
      val slot = wordsSyntax.uint_of_word (rhs low_test) div 4
      val opcode = wordsSyntax.mk_n2w (numSyntax.term_of_int slot, ``:4``)
      val selector = mk_eq (``(15 >< 12) (w:word32) : word4``, opcode)
      val facts = map (aslCompleteLib.word_implies [guard]) [bit, selector]
  in SIMP_CONV see_ss (mops_copy_see_def :: facts) ``mops_copy_see (w:word32)`` end

fun retry_guard conditional guard =
  let val no = aslCompleteLib.dispatch_number conditional
      val checks = strip_conj guard
      val compare = last checks
      val (_,number) = intSyntax.dest_less compare
  in
    if no < 153 then
      let val before_copy = EQT_ELIM (EVAL (intSyntax.mk_leq (number, ``153:int``)))
          val skip = MATCH_MP integerTheory.INT_LE_TRANS
            (CONJ before_copy (CONJUNCT1 mops_copy_see_bounds))
      in SIMP_CONV bool_ss [REWRITE_RULE [GSYM integerTheory.INT_NOT_LT] skip] guard end
    else if no > 184 then
      let val after_copy = EQT_ELIM (EVAL (intSyntax.mk_less (``184:int``, number)))
          val accept = MATCH_MP integerTheory.INT_LET_TRANS
            (CONJ (CONJUNCT2 mops_copy_see_bounds) after_copy)
      in SIMP_CONV bool_ss [accept] guard end
    else
      let val hypotheses = CONJUNCTS (ASSUME guard)
          val matches = LIST_CONJ (butlast hypotheses)
          val exact = copy_index (concl matches) no
          val never = EQF_ELIM (SIMP_CONV int_ss [exact] compare)
          val absurd = MP (NOT_ELIM (PROVE_HYP matches never)) (last hypotheses)
      in EQF_INTRO (NOT_INTRO (DISCH guard absurd)) end
  end

val retry_mops_tac = reduce_load_store_with_tac retry_guard result_set mops_group

fun check_prepared_mops (asms,g) =
  let val outcome = rand (result_set g)
      val check = PART_MATCH (rand o fst o dest_imp) check_mops_outcomes outcome
      val premise = ASSUME (fst (dest_imp (concl check)))
  in strip_assume_tac (MP check premise) (asms,g) end

val close_undefined = asm_simp_tac bool_ss exception_simps

val close_copy_tac =
  assume_prepared_full result_set >>
  Cases_on `(w2w (w >>> 30) : word2) = 0w`
  >- (`(w2w (w >>> 22) : word2) ≠ 3w` by fs[] >>
      drule_all_then assume_tac reject_copy_overlap >>
      check_prepared_mops >>
      decode_copy_tac result_set >>
      PURE_REWRITE_TAC [lemTheory.w2ui_def] >>
      qpat_assum [ANTIQUOTE overlap_copy] (PURE_REWRITE_TAC o single o EQT_INTRO) >>
      asm_simp_tac bool_ss (reject_overlap :: constraint_case :: check_simps)) >>
  decode_copy_tac result_set >> close_undefined

fun copy_range lo hi tac (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
  in if lo <= no andalso no <= hi then tac (asms,g) else ALL_TAC (asms,g) end

Theorem asl_load_store_mops_copy_rejects:
  w && 0x3b200c00w = 0x19000400w ∧
  ¬((w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) = 3w) ∧
  ¬asl_load_store_mops_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >>
  reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >>
  reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >> reduce_mops_tac >>
  reduce_mops_tac >>
  rpt aslCompleteLib.dispatch_once >>
  exclude_shadowed_tac >>
  simp_tac bool_ss [LET_THM] >>
  copy_range 153 156 close_copy_tac >>
  copy_range 157 160 close_copy_tac >>
  copy_range 161 164 close_copy_tac >>
  copy_range 165 168 close_copy_tac >>
  copy_range 169 172 close_copy_tac >>
  copy_range 173 176 close_copy_tac >>
  copy_range 177 180 close_copy_tac >>
  copy_range 181 184 close_copy_tac
QED

val select_mops_tac = reduce_load_store_tac lhs mops_group

fun retry_copy_tac (asms,g) =
  let val number = aslCompleteLib.dispatch_number (lhs g)
      val guard = List.find (can (find_term wordsSyntax.is_word_extract))
                   (aslCompleteLib.word_facts asms) |> valOf
      val seen = copy_index guard number
  in
    (assume_prepared_full lhs >>
     decode_copy_tac lhs >>
     asm_simp_tac bool_ss [seen]) (asms,g)
  end

Triviality mops_copy_retries:
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) = 3w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ⇒
  DecodeA64_LoadStore pc w a =
    {(Ex (Throw (Error_See "Memory Copy and Memory Set")),
      a with regstate := SEE_ref.write_to (mops_copy_see w) a.regstate)}
Proof
  strip_tac >>
  unfold_load_store_tac >>
  select_mops_tac >> select_mops_tac >> select_mops_tac >> select_mops_tac >>
  select_mops_tac >> select_mops_tac >> select_mops_tac >> select_mops_tac >>
  select_mops_tac >> select_mops_tac >> select_mops_tac >> select_mops_tac >>
  select_mops_tac >>
  rpt aslCompleteLib.dispatch_once >>
  exclude_shadowed_tac >>
  simp_tac bool_ss [LET_THM] >>
  copy_range 153 156 retry_copy_tac >>
  copy_range 157 160 retry_copy_tac >>
  copy_range 161 164 retry_copy_tac >>
  copy_range 165 168 retry_copy_tac >>
  copy_range 169 172 retry_copy_tac >>
  copy_range 173 176 retry_copy_tac >>
  copy_range 177 180 retry_copy_tac >>
  copy_range 181 184 retry_copy_tac
QED

Triviality set_stage_bits:
  (subrange_vec_dec (w2w ((w:word32) >>> 12) : word4) 3 2 : word2) = w2w (w >>> 14)
Proof
  simp aslCompleteLib.dispatch_slice_simps >> blastLib.BBLAST_TAC
QED

val overlap_set = left_assoc_disj
  ``(&w2n (w2w ((w:word32) >>> 16) : word5):int) = &w2n (w2w (w >>> 5) : word5) ∨
    (&w2n (w2w (w >>> 16) : word5):int) = &w2n (w2w w : word5) ∨
    (&w2n (w2w (w >>> 5) : word5):int) = &w2n (w2w w : word5) ∨
    (&w2n (w2w w : word5):int) = 31 ∨
    (&w2n (w2w (w >>> 5) : word5):int) = 31``

Triviality reject_set_overlap:
  ¬asl_load_store_mops_pending w ∧
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) = 3w ∧
  ¬word_bit 26 w ∧ (w2w (w >>> 14) : word2) ≠ 3w ⇒
  ^overlap_set
Proof
  rpt strip_tac >>
  drule_all_then mp_tac malformed_set >>
  simp[integerTheory.INT_INJ, wordsTheory.w2n_11, aslLemmasTheory.w2n_eq_n2w] >>
  blastLib.BBLAST_TAC
QED

fun assume_set_encoding (asms,g) =
  let val guard = List.find (can (find_term wordsSyntax.is_word_extract))
                   (aslCompleteLib.word_facts asms) |> valOf
      val not_tagged = aslCompleteLib.word_implies [guard] ``¬word_bit 26 (w:word32)``
  in assume_tac not_tagged (asms,g) end

val close_set_tac =
  assume_set_encoding >>
  assume_prepared_full result_set >>
  Cases_on `(w2w (w >>> 14) : word2) = 3w`
  >- (decode_copy_tac result_set >>
      asm_simp_tac bool_ss (set_stage_bits :: mops_simps @ check_simps)) >>
  drule_all_then assume_tac reject_set_overlap >>
  check_prepared_mops >>
  decode_copy_tac result_set >>
  PURE_REWRITE_TAC [lemTheory.w2ui_def] >>
  qpat_assum [ANTIQUOTE overlap_set] (PURE_REWRITE_TAC o single o EQT_INTRO) >>
  asm_simp_tac bool_ss
    (set_stage_bits :: reject_overlap :: constraint_case :: mops_simps @ check_simps)

val mte_feature = absent_feature_simps [``FEAT_MOPS``, ``FEAT_MTE``]
val close_setg_tac = reject_unavailable_tac
  [armv9_p4Theory.HaveFeatMOPS_def, armv9_p2Theory.HaveMTEExt_def] mte_feature

Triviality mops_retry_rejects:
  w && 0x3b200c00w = 0x19000400w ∧
  (w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) = 3w ∧
  ¬asl_load_store_mops_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = mops_copy_see w ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  retry_mops_tac >> retry_mops_tac >> retry_mops_tac >> retry_mops_tac >>
  retry_mops_tac >> retry_mops_tac >> retry_mops_tac >> retry_mops_tac >>
  retry_mops_tac >> retry_mops_tac >> retry_mops_tac >> retry_mops_tac >>
  retry_mops_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined >>
  simp_tac bool_ss [LET_THM] >>
  copy_range 787 790 close_set_tac >>
  copy_range 792 795 close_setg_tac
QED

Theorem asl_load_store_mops_rejects:
  w && 0x3b200c00w = 0x19000400w ∧ ¬asl_load_store_mops_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ branch_decode_progress w res z ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  Cases_on `(w2w (w >>> 30) : word2) = 0w ∧ (w2w (w >>> 22) : word2) = 3w`
  >- (qpat_x_assum `(w2w (w >>> 30) : word2) = 0w ∧ _` strip_assume_tac >>
      drule_all_then (fn th => PURE_ONCE_REWRITE_TAC [th]) mops_copy_retries >>
      simp_tac bool_ss exception_simps >> strip_tac >>
      CCONTR_TAC >>
      `z = a with regstate := SEE_ref.write_to (mops_copy_see w) a.regstate` by metis_tac[] >>
      `arm64_asl_full z` by metis_tac[full_write_see] >>
      `SEE_ref.read_from z.regstate = mops_copy_see w` by
        simp[armv9_typesTheory.SEE_ref_def, combinTheory.APPLY_UPDATE_THM] >>
      `word_bit 27 w ∧ ¬word_bit 25 w` by
        (qpat_assum `w && 0x3b200c00w = 0x19000400w` mp_tac >> blastLib.BBLAST_TAC) >>
      `arm64_asl_config z` by fs[arm64_asl_full_def] >>
      qpat_x_assum `branch_decode_progress w res z` mp_tac >>
      simp[branch_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def,
           asl_execute_decode_config, asl_dispatch_load_store] >>
      metis_tac[mops_retry_rejects]) >>
  `asl_decode_progress res` by metis_tac[branch_decode_progress_def, asl_decode_progress_def] >>
  metis_tac[asl_load_store_mops_copy_rejects]
QED
