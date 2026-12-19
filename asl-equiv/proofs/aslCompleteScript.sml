(* Per-encoding reverse completeness for the Armv9.4-A profile. *)
Theory aslComplete
Ancestors
  aslStep aslLemmas aslSimAlu aslSimBitOp aslSimBitfield aslSimCompare aslSimCrc
  aslSimCssc aslSimDivide aslSimExtend aslSimExtract aslSimImmediate
  aslCompleteCommon aslCompleteBranchEffects aslCompleteBranchRejection aslCompleteBranchNonVacuity
  aslCompleteLoadStoreAtomic aslCompleteLoadStoreAtomicWitness aslCompleteLoadStoreDecode
  aslCompleteLoadStoreExclusive aslCompleteLoadStoreExclusiveWitness
  aslCompleteLoadStoreLane aslCompleteLoadStoreLiteral aslCompleteLoadStoreMops
  aslCompleteLoadStoreMopsWitness aslCompleteLoadStoreMulti
  aslCompleteLoadStoreOrdered aslCompleteLoadStoreOrderedWitness
  aslCompleteLoadStorePair aslCompleteLoadStoreSingle aslCompleteLoadStoreUnallocated aslSimMem
  aslCompleteFpsimdDecode aslCompleteFpsimdIsa aslCompleteFpsimdPending
  aslCompleteFpsimdAcross aslCompleteFpsimdCrypto aslCompleteFpsimdFp16Misc
  aslCompleteFpsimdThreeDifferent aslCompleteFpsimdThreeSame aslCompleteFpsimdTwoMisc
  aslCompleteFpsimdAcrossNonVacuity aslCompleteFpsimdBf16NonVacuity
  aslCompleteFpsimdFp16NonVacuity1 aslCompleteFpsimdFp16NonVacuity2
  aslCompleteFpsimdFp16NonVacuity3 aslCompleteFpsimdFp16NonVacuity4
  aslCompleteFpsimdThreeSameNonVacuity1 aslCompleteFpsimdThreeSameNonVacuity2
  aslCompleteFpsimdThreeSameNonVacuity3 aslCompleteFpsimdTwoMiscNonVacuity1
  aslCompleteFpsimdTwoMiscNonVacuity2 aslCompleteFpsimdTwoMiscNonVacuity3
  aslCompleteFpsimdTwoMiscNonVacuity4
  aslCompleteFpsimdHighCrypto aslCompleteFpsimdLowTransfer aslCompleteFpsimdScalar
  aslCompleteFpsimdCopy aslCompleteFpsimdElement aslCompleteFpsimdImmediate
  aslCompleteFpsimdScalarPending aslCompleteFpsimdRestPending aslSimSimdByElement
  aslCompleteFpsimdScalarArithmeticNonVacuity aslCompleteFpsimdScalarCompareNonVacuity
  aslCompleteFpsimdScalarIntegerNonVacuity aslCompleteFpsimdScalarTransferNonVacuity
  aslCompleteFpsimdScalarUnaryNonVacuity
  aslCompleteFpsimdExtraNonVacuity1 aslCompleteFpsimdExtraNonVacuity2 aslCompleteFpsimdExtraNonVacuity3
  aslCompleteFpsimdElementNonVacuity1 aslCompleteFpsimdElementNonVacuity2
  aslCompleteFpsimdFixedNonVacuity aslCompleteFpsimdImmediateNonVacuity
  aslSimCryptoAes aslSimCryptoSha aslSimSimdAcross aslSimSimdThreeDifferent
  aslSimSimdThreeSame aslSimSimdTwoMisc
  aslSimLogical aslSimMultiply aslSimScalar aslSimShift arm64Isa arm64Asl
Libs aslCompleteLib aslEvalLib dep_rewrite intLib wordsLib

open aslCompleteLib

val decoded_sim_if = mk_decoded_sim_if ()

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
  (∀asl asl'.
     arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ⇒
     (Value (), asl') ∉ asl_execute w asl) ⇒
  asl_complete_word w
Proof
  strip_tac >> rewrite_tac[asl_complete_word_def] >>
  rpt gen_tac >> strip_tac >>
  SUBGOAL_THEN ``state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w``
    (assume_tac o MATCH_MP asl_next_fetch_profiles) >- (asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `arm64_asl_next _ = _`
    (fn th => rule_assum_tac (PURE_ONCE_REWRITE_RULE [th])) >>
  qpat_x_assum `fetch _ _ = _`
    (fn th => rule_assum_tac (PURE_ONCE_REWRITE_RULE [th])) >>
  qmatch_asmsub_abbrev_tac `seqS (asl_execute w) k prepared` >>
  `arm64_asl_full prepared ∧ SEE_ref.read_from prepared.regstate = -1` by
    fs (Abbr`prepared` :: armv9_typesTheory.SEE_ref_def :: aslEvalLib.rel_simps) >>
  `∀t. (Value (), t) ∉ asl_execute w prepared` by metis_tac[] >>
  metis_tac[seq_no_value]
QED

val progress_simps = [asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                      armv9_p1Theory.IsExceptionTaken_def]

Triviality raw_decode_rejects:
  arm64_asl_config asl ∧
  (∀res z. (res,z) ∈ DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) w asl ⇒
           ¬asl_decode_progress res) ⇒
  (Value (), t) ∉ asl_execute w asl
Proof
  strip_tac >>
  `ExecuteA64 w asl = DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) w asl` by
    simp[asl_execute_decode_config] >>
  `asl_execute w asl = ExecuteA64 w asl` by
    (irule asl_execute_rethrow >> asm_rewrite_tac[] >>
     rpt strip_tac >> first_x_assum drule >> simp[asl_decode_progress_def]) >>
  strip_tac >> gvs[] >> first_x_assum drule >> simp[asl_decode_progress_def]
QED

Triviality decode_reserved_undefined:
  ∃asl'. DecodeA64_Reserved pc w asl = {(Ex (Throw (Error_Undefined ())), asl')}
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
  Cases_on `subrange_vec_dec w 31 16 = (0w:word16)` >>
  Cases_on `SEE_ref.read_from asl.regstate < 1017` >>
  simp[]
QED

Theorem asl_top_unallocated_undefined:
  ∀w pc asl.
    ((28 >< 25) w : word4) ∈ {0w; 1w; 2w; 3w} ⇒
    ∃asl'. DecodeA64 pc w asl = {(Ex (Throw (Error_Undefined ())), asl')}
Proof
  rpt strip_tac >>
  gvs[armv9_p32Theory.DecodeA64_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def,
      sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM,
      armv9_p32Theory.DecodeA64_SME_def, armv9_p32Theory.DecodeA64_SVE_def,
      armv9_p32Theory.DecodeA64_Unallocated1_def,
      armv9_p32Theory.DecodeA64_Unallocated2_def,
      sail2_state_monadTheory.throwS_def, decode_reserved_undefined] >>
  `((31 >< 31) w : word1) = 0w ∨ ((31 >< 31) w : word1) = 1w` by
    blastLib.BBLAST_TAC >>
  gvs[armv9_p32Theory.DecodeA64_SME_def, sail2_state_monadTheory.throwS_def,
      decode_reserved_undefined]
QED

Theorem asl_complete_top_unallocated:
  ∀w. ((28 >< 25) w : word4) ∈ {0w; 1w; 2w; 3w} ⇒ asl_complete_word w
Proof
  gen_tac >> disch_tac >> irule asl_complete_word_of_no_value >>
  rpt gen_tac >> strip_tac >> irule raw_decode_rejects >>
  drule_all_then strip_assume_tac
    (Q.SPECL [`w`, `w2ui (PC_ref.read_from asl.regstate)`, `asl`] asl_top_unallocated_undefined) >>
  qpat_x_assum `∀st. ∃z. _` (qspec_then `asl` strip_assume_tac) >>
  fs[arm64_asl_full_def] >>
  asm_simp_tac (srw_ss()) progress_simps
QED

Triviality asl_dispatch_dataproc_imm:
  ((28 >< 26) w : word3) = 4w ⇒ DecodeA64 pc w = DecodeA64_DataProcImm pc w
Proof
  strip_tac >>
  `((28 >< 25) w : word4) ≠ 0w ∧ ((28 >< 25) w : word4) ≠ 1w ∧
   ((28 >< 25) w : word4) ≠ 2w ∧ ((28 >< 25) w : word4) ≠ 3w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  simp[armv9_p32Theory.DecodeA64_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]
QED

Triviality asl_dispatch_dataproc_reg:
  ((27 >< 25) w : word3) = 5w ⇒ DecodeA64 pc w = DecodeA64_DataProcReg pc w
Proof
  strip_tac >>
  `((28 >< 25) w : word4) ≠ 0w ∧ ((28 >< 25) w : word4) ≠ 1w ∧
   ((28 >< 25) w : word4) ≠ 2w ∧ ((28 >< 25) w : word4) ≠ 3w ∧
   ((28 >< 26) w : word3) ≠ 4w ∧ ((28 >< 26) w : word3) ≠ 5w ∧
   ((25 >< 25) w : word1) ≠ 0w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  simp[armv9_p32Theory.DecodeA64_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]
QED

Triviality asl_complete_word_of_successful_decode:
  (∀pc asl res asl'.
     arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ∧
     asl_decode_progress res ∧ (res, asl') ∈ DecodeA64 pc w asl ⇒
     ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ⇒
  asl_complete_word w
Proof
  Cases_on `∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i` >>
  metis_tac[asl_complete_word_of_sim, asl_complete_word_of_no_value,
            raw_decode_rejects, arm64_asl_full_def]
QED

val dispatch_simps = [asl_decode_clause, sail2_concurrency_interfaceTheory.bind_def,
  sail2_operators_mwordsTheory.subrange_vec_dec_def,
  sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM,
  sail2_state_monadTheory.throwS_def]

val classify_at_most = classify_with word_facts

Triviality encoding_if:
  ((if invalid then NONE else SOME v) = SOME w) ⇔ ¬invalid ∧ v = w
Proof
  Cases_on `invalid` >> simp[]
QED

val flag_bits = flag_bits_at [10, 11, 12, 15, 21, 22, 23, 24, 29, 30, 31]

val encoding_simps = [encode_def, reg_fields_def, insert_field_def,
  bit_op_base_def, cssc_unary_base_def, decoded_sim_if, encoding_if]

fun full_simulations th =
  map (CONJUNCT2 o REWRITE_RULE [asl_sim_both_def]) (CONJUNCTS (SPEC_ALL th))

val imm_simps = List.concat (map full_simulations [asl_sim_add_imm_both,
  asl_sim_pc_address_both, asl_sim_move_wide_both, asl_sim_logical_imm_both,
  asl_sim_bitfield_both, asl_sim_extract_both, asl_sim_cssc_min_max_imm])

val reg_simps = List.concat (map full_simulations [asl_sim_add_carry_both,
  asl_sim_alu_cases_both, asl_sim_add_extend_both, asl_sim_compare_cases_both,
  asl_sim_logical_reg_both, asl_sim_variable_shift_both, asl_sim_multiply_cases_both,
  asl_sim_divide_both, asl_sim_bit_op_both, asl_sim_crc32_both,
  asl_sim_cssc_unary, asl_sim_cssc_min_max_reg])

fun mte_tac (asms, g) =
  let val outcome = rand (fst (dest_imp g))
      fun is_mte tm = is_const tm andalso
        let val name = #Name (dest_thy_const tm)
        in List.exists (fn prefix => String.isPrefix prefix name)
             ["decode_addg_", "decode_subg_", "decode_gmi_", "decode_irg_",
              "decode_subp_", "decode_subps_"]
        end
      val _ = find_term is_mte outcome
      val prepared = rand outcome
      val preservation = PART_MATCH (rand o snd o dest_imp) full_write_see prepared
  in (drule_then assume_tac preservation >>
      TRY (COND_CASES_TAC >> asm_rewrite_tac []) >>
      aslEvalLib.EXEC_AT_TAC ``(outcome,_) ∈ _`` [] >>
      simp dispatch_simps >>
      TRY (strip_tac >> gvs progress_simps >> NO_TAC)) (asms, g)
  end

val imm_fields = map slice_word [(10,6), (16,6), (21,2), (29,2)] @
                 map condition_bit [22,31]

(* An invalid encoding can be rejected without evaluating its execution. *)
fun split_imm_width (asms, g) =
  let val _ = find_term (fn tm => is_eq tm andalso aconv (rhs tm) ``w:word32``) g
  in (Cases_on `word_bit 31 w` >> Cases_on `word_bit 22 w` >>
      simp[flag_field_def] >>
      TRY encoding_tac >> simp[]) (asms, g)
  end

(* Fixed opcode fields can decide the decoder's internal opcode dispatch
   before evaluating the monadic guard. *)
fun fix_word2_opcode field (asms, g) =
  let val _ = find_term (aconv field) g
      val facts = word_facts asms
      val values = [``0w:word2``, ``1w:word2``, ``2w:word2``, ``3w:word2``]
      val eq = tryfind (fn value => word_implies facts (mk_eq (field, value))) values
  in PURE_ONCE_REWRITE_TAC [eq] (asms, g) end

fun selected_decoder g =
  let val outcome = if is_imp g then snd (pred_setSyntax.dest_in (fst (dest_imp g)))
                    else lhs (snd (dest_exists (snd (dest_conj (snd (dest_disj g))))))
  in #Name (dest_thy_const (fst (strip_comb outcome))) end

fun split_decode_width prefixes (asms, g) =
  let val name = selected_decoder g
      fun fixed_width goal =
        let val eq = word_truth (word_facts asms) ``word_bit 31 (w:word32)``
            val width = if aconv (rhs (concl eq)) ``T`` then EQT_ELIM eq else EQF_ELIM eq
        in assume_tac width goal end
  in if List.exists (fn prefix => String.isPrefix prefix name) prefixes
     then (fixed_width ORELSE Cases_on `word_bit 31 w`) (asms, g)
     else ALL_TAC (asms, g)
  end

Triviality value_not_exception:
  (Value v,t) ≠ (Ex e,s)
Proof
  simp[]
QED

val rejection_simps = [sail2_state_monadTheory.throwS_def,
  sail2_state_monadTheory.failS_def, pred_setTheory.IN_INSERT,
  pred_setTheory.NOT_IN_EMPTY, value_not_exception] @ progress_simps

Triviality bind_conditional:
  bindS (if test then yes else no) k =
  if test then bindS yes k else bindS no k
Proof
  Cases_on `test` >> simp[]
QED

Triviality bind_to_throw_no_value:
  (Value v, t) ∉ bindS m (λ_. throwS e) s
Proof
  simp[sail2_state_monadTheory.bindS_def, pred_setTheory.IN_BIGUNION,
       pred_setTheory.IN_IMAGE, PULL_EXISTS] >>
  rpt strip_tac >> PairCases_on `x` >> Cases_on `x0` >>
  gvs[sail2_state_monadTheory.throwS_def]
QED

Triviality decode_reg_extend_then_throw:
  bindS (DecodeRegExtend op) (λ_. throwS e) s = {(Ex (Throw e), s)}
Proof
  wordsLib.Cases_on_word_value `op` >>
  simp[armv9_p7Theory.DecodeRegExtend_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       sail2_state_monadTheory.throwS_def, pred_setTheory.BIGUNION_INSERT,
       pred_setTheory.BIGUNION_EMPTY]
QED

Triviality word1_not_zero:
  (x:word1) ≠ 0w ⇔ x = 1w
Proof
  blastLib.BBLAST_TAC
QED

Triviality evaluated_bit_is_zero:
  l2n 2 (bitify [] [b]) MOD 2 = 0 ⇔ ¬b
Proof
  Cases_on `b` >> EVAL_TAC
QED

val word1_distinct = EVAL ``(0w:word1) = 1w``
val word1_distinct_sym = EVAL ``(1w:word1) = 0w``

fun expose_rejection_at select (goal as (_, g)) =
  let val outcome = select g
      val {Thy, Name, ...} = dest_thy_const (fst (strip_comb outcome))
  in asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss ++ wordsLib.SIZES_ss ++
                   wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
       [DB.fetch Thy (Name ^ "_def"), LET_THM, pairTheory.UNCURRY,
        sail2_concurrency_interfaceTheory.bind_def, bind_return_fail, bind_throw,
        bind_conditional, bind_to_throw_no_value, lemTheory.w2ui_def,
        integerTheory.int_gt, integerTheory.INT_LT,
        undefined_overrideTheory.undefined_bool0_def,
        undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.undefined_int0_def,
        decode_bit_masks64_word, decode_bit_masks32_word,
        word1_distinct, word1_distinct_sym, word1_not_zero, vec_of_bits_at] goal
  end

val expose_rejection = expose_rejection_at (snd o pred_setSyntax.dest_in o dest_neg)

fun reject_unencodable_tac (goal as (_, g)) =
  if is_imp g then (PURE_ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] >> disch_tac) goal
  else ALL_TAC goal

Triviality pc_address_class:
  0x1F000000w && (w:word32) = 0x10000000w ⇔
  ((28 >< 24) w : word5) = 16w
Proof
  blastLib.BBLAST_TAC
QED

Triviality pc_address_not_bit_op:
  ((28 >< 24) (w:word32) : word5) = 16w ⇒
  0x7FFFFC00w && w ≠ 0x5AC00000w ∧ 0x7FFFFC00w && w ≠ 0x5AC00400w ∧
  0x7FFFFC00w && w ≠ 0x5AC00800w ∧ 0x7FFFFC00w && w ≠ 0x5AC00C00w ∧
  0x7FFFFC00w && w ≠ 0x5AC01000w ∧ 0x7FFFFC00w && w ≠ 0x5AC01400w
Proof
  blastLib.BBLAST_TAC
QED

(* The tag arithmetic clauses are outside the base integer decoder. *)
Definition asl_dataproc_imm_mte_def:
  asl_dataproc_imm_mte (w:word32) ⇔
    ((15 >< 14) w : word2) = 0w ∧
    (((31 >< 22) w : word10) = 0b1001000110w ∨
     ((31 >< 22) w : word10) = 0b1101000110w)
End

Triviality disj_as_imp:
  (p ∨ q) ⇔ (¬p ⇒ q)
Proof
  Cases_on `p` >> simp[]
QED

fun assume_decode_rejection (goal as (_, g)) =
  if is_disj g then (ONCE_REWRITE_TAC [disj_as_imp] >> strip_tac) goal
  else ALL_TAC goal

Triviality decoded_total_sim_if:
  (∃j. (if ok then SOME i else NONE) = SOME j ∧ asl_sim_full j ∧
       ∀s. ∃s'. execute_with functional_storage j s = Next s') ⇔
  ok ∧ asl_sim_full i ∧ ∀s. ∃s'. execute_with functional_storage i s = Next s'
Proof
  Cases_on `ok` >> simp[]
QED

Triviality decoded_none_if:
  ((if ok then SOME i else NONE) = NONE) ⇔ ¬ok
Proof
  Cases_on `ok` >> simp[]
QED

fun reduce_exception (goal as (_, g)) =
  let val outcome = lhs (snd (dest_exists g))
      val th = aslEvalLib.EXEC outcome
  in PURE_ONCE_REWRITE_TAC [th] goal end

fun focus_fallthrough (goal as (_, g)) =
  let val _ = match_term ``decode armv9_4 w = NONE`` (snd (dest_disj g))
  in DISJ2_TAC goal end

fun split_classifier_test (goal as (_, g)) =
  let val opt_case = find_term
        (can (match_term ``option$option_CASE (if c then x else y : arm64_instr option) z k``)) g
      val (guard, _, _) = boolSyntax.dest_cond (hd (snd (strip_comb opt_case)))
  in (ASM_CASES_TAC guard >> asm_rewrite_tac []) goal end

val fallthrough_facts = List.filter (fn tm =>
  case free_vars tm of [v] => aconv v ``w:word32`` | _ => false)

fun close_word_goal (asms, g) =
  ACCEPT_TAC (word_implies (fallthrough_facts asms) g) (asms, g)

Triviality mask_mismatch_bit26:
  ¬word_bit 26 (w:word32) ∧ word_bit 26 (pat:word32) ⇒ w && mask ≠ pat
Proof
  strip_tac >>
  disch_then (mp_tac o AP_TERM ``word_bit 26 : word32 -> bool``) >>
  asm_simp_tac bool_ss [wordsTheory.word_bit_and]
QED

Triviality dataproc_imm_not_simd:
  ((28 >< 26) w : word3) = 4w ⇒ classify_simd feat w d n m = NONE
Proof
  strip_tac >>
  `¬word_bit 26 w` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  PURE_REWRITE_TAC [classify_simd_def, LET_THM, simd_transfer_base_def,
                    aes_base_def, fp_unary_base_def, fp_binary_base_def] >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    [mask_mismatch_bit26, wordsTheory.word_bit_and]
QED

Triviality dataproc_imm_decodes_or_undefined:
  ∀w pc asl.
    ((28 >< 26) w : word3) = 4w ∧ ¬asl_dataproc_imm_mte w ∧
    SEE_ref.read_from asl.regstate = -1 ⇒
    (∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i ∧
         ∀s. ∃s'. execute_with functional_storage i s = Next s') ∨
    (decode armv9_4 w = NONE ∧
     ∃asl'. DecodeA64_DataProcImm pc w asl = {(Ex (Throw (Error_Undefined ())), asl')})
Proof
  rpt gen_tac >> strip_tac >>
  fs[asl_dataproc_imm_mte_def, LEFT_AND_OVER_OR] >>
  asm_simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss)
    (armv9_p32Theory.DecodeA64_DataProcImm_def :: dispatch_simps) >>
  rpt dispatch_once >> fs[] >>
  TRY focus_fallthrough >>
  rpt (qpat_x_assum `_ ∧ _` strip_assume_tac) >>
  TRY (split_decode_width ["decode_adr"]) >>
  rewrite_tac [decode_def, classification] >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  asm_simp_tac bool_ss [pc_address_class, pc_address_not_bit_op] >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  simp (decoded_total_sim_if :: decoded_none_if :: execute_with_def ::
        imm_simps @ encoding_simps) >>
  simp flag_bits >>
  TRY encoding_tac >> simp[] >>
  TRY split_imm_width >>
  TRY split_classifier_test >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  simp (decoded_none_if :: encoding_simps) >>
  TRY split_classifier_test >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  simp (decoded_none_if :: encoding_simps) >>
  assume_decode_rejection >>
  Cases_on `word_bit 31 w` >> Cases_on `word_bit 22 w` >>
  asm_rewrite_tac imm_fields >>
  fs[] >>
  TRY (fix_word2_opcode ``w2w ((w:word32) >>> 29) : word2``) >>
  TRY (expose_rejection_at (lhs o snd o dest_exists)) >>
  asm_simp_tac bool_ss
    (evaluated_bit_is_zero :: wordsTheory.word_bit_def :: rejection_simps) >>
  TRY reduce_exception >>
  gvs (evaluated_bit_is_zero :: wordsTheory.word_bit_def :: rejection_simps) >>
  simp[flag_field_def] >>
  TRY close_word_goal >>
  TRY (classify_with fallthrough_facts 8) >> TRY (classify_with fallthrough_facts 8) >>
  TRY split_classifier_test >>
  TRY (classify_with fallthrough_facts 8) >> TRY (classify_with fallthrough_facts 8) >>
  TRY (classify_with fallthrough_facts 8) >> TRY (classify_with fallthrough_facts 8) >>
  TRY split_classifier_test >>
  TRY (classify_with fallthrough_facts 8) >> TRY (classify_with fallthrough_facts 8) >>
  TRY (classify_with fallthrough_facts 8) >> TRY (classify_with fallthrough_facts 8) >>
  gvs (decoded_none_if :: flag_field_def :: encoding_simps) >>
  TRY close_word_goal >>
  asm_simp_tac (srw_ss()) [dataproc_imm_not_simd]
QED

Triviality seq_exception:
  m s = {(Ex e, t)} ⇒ seqS m k s = {(Ex e, t)}
Proof
  simp[sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem asl_dataproc_imm_undefined:
  ∀w s asl.
    ((28 >< 26) w : word3) = 4w ∧ ¬asl_dataproc_imm_mte w ∧
    state_rel s asl ∧ arm64_asl_full asl ∧ s.pc && 3w = 0w ∧
    fetch functional_storage s = w ⇒
    (decode armv9_4 w = NONE ⇔
     ∃asl'. arm64_asl_next asl = {(Ex (Throw (Error_Undefined ())), asl')})
Proof
  rpt gen_tac >> strip_tac >>
  SUBGOAL_THEN ``state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w``
    (assume_tac o MATCH_MP asl_next_fetch_profiles) >- (asm_rewrite_tac[] >> simp[]) >>
  qpat_assum `fetch _ _ = _` (fn fetch_eq =>
    qpat_x_assum `arm64_asl_next _ = _`
      (assume_tac o PURE_ONCE_REWRITE_RULE [fetch_eq])) >>
  qmatch_asmsub_abbrev_tac `seqS (asl_execute w) k prepared` >>
  `SEE_ref.read_from prepared.regstate = -1` by
    fs (Abbr`prepared` :: armv9_typesTheory.SEE_ref_def :: aslEvalLib.rel_simps) >>
  `PC_ref.read_from prepared.regstate = s.pc ∧ arm64_asl_config prepared` by
    fs (Abbr`prepared` :: aslEvalLib.rel_simps) >>
  `DecodeA64 (w2ui s.pc) w = DecodeA64_DataProcImm (w2ui s.pc) w` by
    metis_tac[asl_dispatch_dataproc_imm] >>
  drule_all_then (qspec_then `w2ui s.pc` strip_assume_tac) dataproc_imm_decodes_or_undefined
  >- (first_x_assum (qspec_then `s` strip_assume_tac) >>
      `encode i = SOME (fetch functional_storage s)` by metis_tac[encode_of_decode] >>
      qpat_x_assum `asl_sim_full i`
        (mp_tac o Q.SPECL [`s`, `s'`, `asl`] o REWRITE_RULE [asl_sim_full_def]) >>
      impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `next` strip_assume_tac) >>
      simp[Once (ASSUME ``arm64_asl_next asl = {(Value (), next)}``)]) >>
  `ExecuteA64 w prepared = {(Ex (Throw (Error_Undefined ())), asl')}` by
    (DEP_REWRITE_TAC[asl_execute_decode_config] >> asm_rewrite_tac[]) >>
  `asl_execute w prepared = ExecuteA64 w prepared` by
    (irule asl_execute_rethrow >> simp progress_simps) >>
  asm_rewrite_tac[] >> qexists_tac `asl'` >>
  irule seq_exception >> asm_rewrite_tac[]
QED

Triviality dataproc_imm_mte_no_value:
  ∀w pc asl res asl'.
    asl_dataproc_imm_mte w ∧ arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ∧
    asl_decode_progress res ⇒
    (res, asl') ∈ DecodeA64_DataProcImm pc w asl ⇒ F
Proof
  rpt gen_tac >> strip_tac >>
  fs[asl_dataproc_imm_mte_def] >>
  `((30 >< 23) w : word8) = w2w (((31 >< 22) w : word10) >>> 1) ∧
   ((28 >< 24) w : word5) = 17w` by
    (qpat_assum `((31 >< 22) w : word10) = _` mp_tac >> blastLib.BBLAST_TAC) >>
  asm_simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss ++ wordsLib.WORD_GROUND_ss)
    (armv9_p32Theory.DecodeA64_DataProcImm_def :: dispatch_simps) >>
  rpt dispatch_once >>
  simp (progress_simps @ [sail2_state_monadTheory.throwS_def]) >>
  TRY mte_tac >>
  (fn (asms, g) => CONTR_TAC (word_implies (fallthrough_facts asms) ``F``) (asms, g))
QED

Theorem asl_complete_dataproc_imm:
  ∀w. ((28 >< 26) w : word3) = 4w ⇒ asl_complete_word w
Proof
  rpt strip_tac >> irule asl_complete_word_of_successful_decode >>
  rpt gen_tac >> strip_tac >>
  `DecodeA64 pc w = DecodeA64_DataProcImm pc w` by metis_tac[asl_dispatch_dataproc_imm] >>
  Cases_on `asl_dataproc_imm_mte w`
  >- metis_tac[dataproc_imm_mte_no_value] >>
  drule_all_then (qspec_then `pc` strip_assume_tac) dataproc_imm_decodes_or_undefined
  >- metis_tac[] >>
  fs progress_simps
QED

(* The register slice leaves these FlagM and pointer-authentication
   dispatch clauses for the next slice. *)
Definition asl_dataproc_reg_pending_def:
  asl_dataproc_reg_pending (w:word32) ⇔
    ((31 >< 14) w : 18 word) = 0b110110101100000100w ∨
    (((31 >< 21) w : word11) = 0b10011010110w ∧
     ((15 >< 10) w : word6) = 0b001100w) ∨
    (((31 >< 11) w : 21 word) = 0b110110101100000101000w ∧
     ((9 >< 5) w : word5) = 31w) ∨
    (((31 >< 21) w : word11) = 0b10111010000w ∧
     ((14 >< 10) w : word5) = 1w ∧ ((4 >< 4) w : word1) = 0w) ∨
    (((31 >< 15) w : 17 word) = 0b00111010000000000w ∧
     ((13 >< 10) w : word4) = 2w ∧ ((4 >< 0) w : word5) = 13w)
End

fun pending_reg_tac (asms, g) =
  let val pending = rhs (concl (SPEC_ALL asl_dataproc_reg_pending_def))
      val proof = word_implies (word_facts asms) pending
  in (assume_tac (PURE_REWRITE_RULE [GSYM asl_dataproc_reg_pending_def] proof) >>
      simp[]) (asms, g)
  end

val reg_fields = map slice_word [(10,2), (10,3), (10,6), (22,2), (29,2)] @
                 map condition_bit [10,21,29,30,31]

(* Once the arm64-hol encoding test is established, negative tests of
   earlier Sail dispatch clauses are irrelevant to the selected decoder. *)
val discard_earlier_clauses = POP_ASSUM_LIST (fn ths =>
  MAP_EVERY assume_tac (List.filter (fn th =>
    let val tm = concl th in
      not (is_neg tm andalso can (find_term wordsSyntax.is_word_extract) tm)
    end) (List.rev ths)))

Triviality select_opc_fields:
  word_bit 0 (1w && w2w (w2w ((w:word32) >>> 10) : word5) ||
              (if word_bit 30 w then 2w else 0w) : word2) = word_bit 10 w ∧
  word_bit 1 (1w && w2w (w2w (w >>> 10) : word5) ||
              (if word_bit 30 w then 2w else 0w) : word2) = word_bit 30 w
Proof
  Cases_on `word_bit 30 w` >> asm_rewrite_tac [] >> blastLib.BBLAST_TAC
QED

fun split_reg_opcode (asms, g) =
  let val name = selected_decoder g
  in if String.isPrefix "decode_crc" name then
       wordsLib.Cases_on_word_value `w2w ((w:word32) >>> 10) : word2` (asms, g)
     else if String.isPrefix "decode_rev_" name then
       Cases_on `word_bit 10 w` (asms, g)
     else ALL_TAC (asms, g)
  end

Triviality dataproc_reg_success_decodes:
  ∀w pc asl res asl'.
    ¬asl_dataproc_reg_pending w ∧
    arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ∧
    asl_decode_progress res ⇒
    (res, asl') ∈ DecodeA64_DataProcReg pc w asl ⇒
    ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac [armv9_p32Theory.DecodeA64_DataProcReg_def,
               sail2_concurrency_interfaceTheory.bind_def] >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [asl_decode_clause] >>
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) dispatch_slice_simps >>
  rpt dispatch_once >>
  simp progress_simps >>
  TRY pending_reg_tac >>
  TRY mte_tac >>
  TRY (split_decode_width ["decode_rev", "decode_crc"]) >>
  TRY split_reg_opcode >>
  rewrite_tac [decode_def, classification] >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  asm_rewrite_tac [] >>
  TRY (classify_at_most 5) >>
  TRY (classify_at_most 5) >> TRY (classify_at_most 5) >>
  simp_tac bool_ss [optionTheory.option_case_def, decoded_sim_if] >>
  simp_tac bool_ss reg_simps >>
  simp_tac bool_ss (select_opc_fields :: encoding_simps) >>
  simp flag_bits >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss) [flag_field_def] >>
  TRY encoding_tac >> simp[] >>
  reject_unencodable_tac >>
  discard_earlier_clauses >>
  Cases_on `word_bit 31 w` >>
  fs[] >>
  TRY (qpat_x_assum `(_,_) ∈ _` mp_tac >> simp_tac bool_ss []) >>
  simp_tac bool_ss reg_fields >>
  TRY (fix_word2_opcode ``w2w ((w:word32) >>> 29) : word2``) >>
  TRY (fix_word2_opcode ``w2w ((w:word32) >>> 10) : word2``) >>
  TRY expose_rejection >> simp_tac bool_ss rejection_simps >>
  gvs (evaluated_bit_is_zero :: wordsTheory.word_bit_def ::
       rejection_simps @ dispatch_simps) >>
  simp[decode_reg_extend_then_throw, bind_to_throw_no_value,
       armv9_p1Theory.undefined_LogicalOp_def, undefined_overrideTheory.internal_pick1_def,
       armv9_p3Theory.HaveCRCExt_def, armv9_p1Theory.IsFeatureImplemented_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.throwS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY] >>
  TRY (strip_tac >> gvs progress_simps >> NO_TAC)
QED

Theorem asl_complete_dataproc_reg:
  ∀w. ((27 >< 25) w : word3) = 5w ∧ ¬asl_dataproc_reg_pending w ⇒
      asl_complete_word w
Proof
  rpt strip_tac >> irule asl_complete_word_of_successful_decode >>
  asm_simp_tac bool_ss [asl_dispatch_dataproc_reg] >>
  metis_tac[dataproc_reg_success_decodes]
QED

Triviality asl_dispatch_branch_exc_sys:
  ((28 >< 26) w : word3) = 5w ⇒
  DecodeA64 pc w = DecodeA64_BranchExcSys pc w
Proof
  strip_tac >>
  `((28 >< 25) w : word4) ≠ 0w ∧ ((28 >< 25) w : word4) ≠ 1w ∧
   ((28 >< 25) w : word4) ≠ 2w ∧ ((28 >< 25) w : word4) ≠ 3w ∧
   ((28 >< 26) w : word3) ≠ 4w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  simp[armv9_p32Theory.DecodeA64_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]
QED

val branch_simps = List.concat (map full_simulations [asl_sim_scalar_cases_both, asl_sim_nop_both])

Triviality test_branch_bit:
  word_bit 5 ((if word_bit 31 w then 32w else 0w) ||
    w2w (w2w ((w:word32) >>> 19) : word5) : word6) = word_bit 31 w
Proof
  Cases_on `word_bit 31 w` >> asm_rewrite_tac [] >> blastLib.BBLAST_TAC
QED

val classify_branch = classify_at_most 2

Triviality complete_modeled_branch:
  ((31 >< 26) w : word6) = 5w ∨ ((31 >< 26) w : word6) = 37w ∨
  ((31 >< 24) w : word8) = 0x54w ∧ ((4 >< 4) w : word1) = 0w ∨
  ((30 >< 24) w : word7) = 0x34w ∨ ((30 >< 24) w : word7) = 0x35w ∨
  ((30 >< 24) w : word7) = 0x36w ∨ ((30 >< 24) w : word7) = 0x37w ∨
  ((31 >< 10) w : 22 word) = 0x3587C0w ∧ ((4 >< 0) w : word5) = 0w ∨
  ((31 >< 10) w : 22 word) = 0x358FC0w ∧ ((4 >< 0) w : word5) = 0w ∨
  ((31 >< 10) w : 22 word) = 0x3597C0w ∧ ((4 >< 0) w : word5) = 0w ∨
  w = 0xD503201Fw ⇒ asl_complete_word w
Proof
  Cases_on `w = 0xD503201Fw`
  >- (strip_tac >> irule asl_complete_word_of_sim >> qexists_tac `Nop` >>
      simp branch_simps >> EVAL_TAC) >>
  strip_tac >> gvs[] >> irule asl_complete_word_of_sim >>
  rewrite_tac [decode_def, classification] >>
  classify_branch >> classify_branch >> classify_branch >> classify_branch >>
  simp_tac bool_ss (optionTheory.option_case_def :: decoded_sim_if :: branch_simps) >>
  simp_tac bool_ss (test_branch_bit :: encoding_simps) >>
  simp (flag_field_def :: branch_simps @ flag_bits) >>
  qpat_x_assum `w ≠ 0xd503201fw` kall_tac >>
  rpt (pop_assum mp_tac) >>
  blastLib.BBLAST_TAC
QED

Triviality reject_debug_return:
  arm64_asl_full a ⇒
  IMAGE FST (decode_dcps1_aarch64_instrs_system_exceptions_debug_exception ll imm a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_dcps2_aarch64_instrs_system_exceptions_debug_exception ll imm a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_dcps3_aarch64_instrs_system_exceptions_debug_exception ll imm a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_drps_aarch64_instrs_branch_unconditional_dret () a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >> Cases_on `ll = 0w` >> rpt conj_tac >>
  aslEvalLib.EXEC_AT_TAC ``IMAGE FST results`` [] >>
  simp[sail2_state_monadTheory.throwS_def, COND_RATOR, COND_RAND]
QED

Triviality reject_exception_return:
  arm64_asl_full a ⇒
  IMAGE FST (decode_eret_aarch64_instrs_branch_unconditional_eret op4 rn m pac a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_ereta_aarch64_instrs_branch_unconditional_eret op4 rn m pac a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >> rpt conj_tac >>
  aslEvalLib.EXEC_AT_TAC ``IMAGE FST results`` [] >>
  simp[sail2_state_monadTheory.throwS_def, COND_RATOR, COND_RAND]
QED

Triviality reject_hypervisor_monitor_call:
  arm64_asl_full a ⇒
  IMAGE FST (decode_hvc_aarch64_instrs_system_exceptions_runtime_hvc imm a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_smc_aarch64_instrs_system_exceptions_runtime_smc imm a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >> rpt conj_tac >>
  aslEvalLib.EXEC_AT_TAC ``IMAGE FST results`` [] >>
  simp[sail2_state_monadTheory.throwS_def, COND_RATOR, COND_RAND]
QED

Triviality tme_unavailable:
  arm64_asl_full a ⇒ HaveTME () a = {(Value F, a)}
Proof
  strip_tac >> irule tme_disabled >>
  fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def]
QED

val branch_monad_simps = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.throwS_def,
  sail2_state_monadTheory.returnS_def, pred_setTheory.BIGUNION_INSERT,
  pred_setTheory.BIGUNION_EMPTY]

Triviality reject_tme:
  arm64_asl_full a ⇒
  IMAGE FST (decode_tcancel_aarch64_instrs_system_tme_tcancel imm a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_tcommit_aarch64_instrs_system_tme_tcommit () a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_ttest_aarch64_instrs_system_tme_ttest rt a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >>
  imp_res_tac tme_unavailable >>
  simp (branch_monad_simps @
    [armv9_p31Theory.decode_tcancel_aarch64_instrs_system_tme_tcancel_def,
     armv9_p31Theory.decode_tcommit_aarch64_instrs_system_tme_tcommit_def,
     armv9_p31Theory.decode_ttest_aarch64_instrs_system_tme_ttest_def])
QED

Triviality d128_unavailable:
  arm64_asl_full a ⇒ HaveSysReg128 () a = {(Value F, a)} ∧
                      HaveSysInstr128 () a = {(Value F, a)}
Proof
  strip_tac >> conj_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  simp[asl_features_v94_eq] >> EVAL_TAC
QED

Triviality reject_d128:
  arm64_asl_full a ⇒
  IMAGE FST (decode_mrrs_aarch64_instrs_system_register_system_128 rt op2 crm crn op1 op0 l a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_msrr_aarch64_instrs_system_register_system_128 rt op2 crm crn op1 op0 l a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_sysp_aarch64_instrs_system_sysops_128 rt op2 crm crn op1 l a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >> imp_res_tac d128_unavailable >>
  simp (branch_monad_simps @
    [armv9_p30Theory.decode_mrrs_aarch64_instrs_system_register_system_128_def,
     armv9_p30Theory.decode_msrr_aarch64_instrs_system_register_system_128_def,
     armv9_p31Theory.decode_sysp_aarch64_instrs_system_sysops_128_def])
QED

Triviality reject_pac_branch_modifier:
  arm64_asl_full a ∧ rm ≠ 31w ⇒
  IMAGE FST (decode_bra_aarch64_instrs_branch_unconditional_register
              rm rn key 1w 0w 0w a) = {Ex (Throw (Error_Undefined ()))} ∧
  IMAGE FST (decode_blra_aarch64_instrs_branch_unconditional_register
              rm rn key 1w 1w 0w a) = {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >>
  `w2n rm ≠ 31` by metis_tac[SIMP_RULE (srw_ss()) []
    (Q.INST [`w` |-> `rm`, `k` |-> `31`] (SPEC_ALL word5_eq_n2w))] >>
  conj_tac >>
  aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >>
  simp[lemTheory.w2ui_def]
QED

Triviality retry_msr_immediate_no_value:
  ((31 >< 19) w : 13 word) = 0b1101010100000w ∧
  ((15 >< 12) w : word4) = 4w ∧ ((4 >< 0) w : word5) = 31w ∧
  w ≠ 0xd500403fw ∧ SEE_ref.read_from a.regstate = 703 ⇒
  DecodeA64_BranchExcSys pc w a = {(Ex (Throw (Error_Undefined ())),a)}
Proof
  strip_tac >>
  rewrite_tac [armv9_p31Theory.DecodeA64_BranchExcSys_def,
               sail2_concurrency_interfaceTheory.bind_def] >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [asl_decode_clause_at_see] >>
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) dispatch_slice_simps >>
  resolve_see_tests >> resolve_see_tests >> resolve_see_tests >>
  resolve_see_tests >> resolve_see_tests >> resolve_see_tests >>
  resolve_see_tests >> resolve_see_tests >> simp[sail2_state_monadTheory.throwS_def]
QED

Definition asl_branch_exc_sys_pending_def:
  asl_branch_exc_sys_pending (w:word32) ⇔
    (((31 >< 10) w : 22 word) = 0b1101010100000011001000w ∧ ((8 >< 6) w : 3 word) = 0b110w ∧ ((4 >< 0) w : 5 word) = 0b11111w) ∨ (* autia *)
    (((31 >< 10) w : 22 word) = 0b1101010100000011001000w ∧ ((8 >< 6) w : 3 word) = 0b111w ∧ ((4 >< 0) w : 5 word) = 0b11111w) ∨ (* autib *)
    w = 0xD500405Fw ∨ (* axflag *)
    (((31 >< 24) w : 8 word) = 0x54w ∧ ((4 >< 4) w : 1 word) = 0b1w) ∨ (* bc_cond *)
    (((31 >< 25) w : 7 word) = 0b1101011w ∧ ((23 >< 11) w : 13 word) = 0b0011111100001w ∧
       (word_bit 24 w ∨ ((4 >< 0) w : word5) = 31w)) ∨ (* blra *)
    (((31 >< 25) w : 7 word) = 0b1101011w ∧ ((23 >< 11) w : 13 word) = 0b0001111100001w ∧
       (word_bit 24 w ∨ ((4 >< 0) w : word5) = 31w)) ∨ (* bra *)
    (((31 >< 11) w : 21 word) = 0b110101100101111100001w ∧ ((9 >< 0) w : 10 word) = 0b1111111111w) ∨ (* reta *)
    (((31 >< 8) w : 24 word) = 0xD50324w ∧ ((5 >< 0) w : 6 word) = 0b011111w) ∨ (* bti *)
    w = 0xD503251Fw ∨ (* chkfeat *)
    w = 0xD50322DFw ∨ (* clrbhb *)
    w = 0xD503229Fw ∨ (* csdb *)
    w = 0xD50320DFw ∨ (* dgh *)
    w = 0xD503221Fw ∨ (* esb *)
    w = 0xD503227Fw ∨ (* gcsb *)
    (((31 >< 12) w : 20 word) = 0xD5032w ∧ ((4 >< 0) w : word5) = 31w ∧
     w ∉ {0xD503201Fw; 0xD503251Fw; 0xD50322DFw; 0xD503229Fw;
          0xD50320DFw; 0xD503221Fw; 0xD503227Fw; 0xD50320FFw;
          0xD503211Fw; 0xD503231Fw; 0xD503233Fw;
          0xD503215Fw; 0xD503235Fw; 0xD503237Fw} ∧
     ¬(((31 >< 8) w : 24 word) = 0xD50324w ∧ ((5 >< 0) w : 6 word) = 0b011111w) ∧
     ¬(((31 >< 10) w : 22 word) = 0b1101010100000011001000w ∧
       ((8 >< 6) w : word3) ∈ {6w; 7w})) ∨ (* hint *)
    w = 0xD500401Fw ∨ (* cfinv *)
    (((31 >< 12) w : 20 word) = 0xD5033w ∧ ((7 >< 0) w : 8 word) = 0x5Fw) ∨ (* clrex *)
    (((31 >< 12) w : 20 word) = 0xD5033w ∧ ((7 >< 0) w : 8 word) = 0xBFw) ∨ (* dmb *)
    (((31 >< 12) w : 20 word) = 0xD5033w ∧ ((7 >< 0) w : 8 word) = 0x9Fw) ∨ (* dsb *)
    (((31 >< 12) w : 20 word) = 0xD5033w ∧ ((9 >< 0) w : 10 word) = 0b1000111111w) ∨ (* dsb *)
    (((31 >< 12) w : 20 word) = 0xD5033w ∧ ((7 >< 0) w : 8 word) = 0xDFw) ∨ (* isb *)
    ((31 >< 20) w : 12 word) = 0xD53w ∨ (* mrs *)
    ((31 >< 20) w : 12 word) = 0xD51w ∨ (* msr_reg *)
    (((31 >< 19) w : 13 word) = 0x1AA0w ∧ ((15 >< 12) w : word4) = 4w ∧
     ((4 >< 0) w : word5) = 31w ∧ ((18 >< 16) w : word3) = 3w ∧
     ((7 >< 5) w : word3) ∈ {1w; 2w; 6w; 7w}) ∨ (* msr_imm *)
    w ∈ {0xD503211Fw; 0xD503231Fw; 0xD503233Fw} ∨ (* pacia *)
    w ∈ {0xD503215Fw; 0xD503235Fw; 0xD503237Fw} ∨ (* pacib *)
    w = 0xD50330FFw ∨ (* sb *)
    ((31 >< 19) w : 13 word) = 0b1101010100001w ∨ (* sys *)
    ((31 >< 5) w : 27 word) = 0b110101010000001100010000000w ∨ (* wfet *)
    ((31 >< 5) w : 27 word) = 0b110101010000001100010000001w ∨ (* wfit *)
    w = 0xD500403Fw ∨ (* xaflag *)
    w = 0xD50320FFw ∨ (* xpac *)
    ((31 >< 5) w : 27 word) ∈ {0x6A95BB9w; 0x6A95BBBw} (* sysl *)
End

(* Check all HINT selectors against the disjuncts in pending-mask order. *)
val _ =
  let
    val equation = concl (SPEC_ALL asl_branch_exc_sys_pending_def)
    val word = rand (lhs equation)
    val masks = strip_disj (rhs equation)
    val named_hints =
      [([12,13,28,29], 0),  (* AUTIA *)
       ([14,15,30,31], 1),  (* AUTIB *)
       ([32,34,36,38], 7),  (* BTI *)
       ([40], 8),          (* CHKFEAT *)
       ([22], 9),          (* CLRBHB *)
       ([20], 10),         (* CSDB *)
       ([6], 11),          (* DGH *)
       ([16], 12),         (* ESB *)
       ([19], 13),         (* GCSB *)
       ([8,24,25], 24),    (* PACIA retry *)
       ([10,26,27], 25),   (* PACIB retry *)
       ([7], 31)]          (* XPACLRI retry *)
    fun check selector =
      let
        val encoding = 0xD503201F + 32 * selector
        val literal = wordsSyntax.mk_wordii (encoding, 32)
        val selected = if selector = 0 then [] else
          case List.find (fn (selectors, _) => List.exists (equal selector) selectors) named_hints of
            SOME (_, index) => [index]
          | NONE => [14]
        val actual = listSyntax.mk_list (map (subst [word |-> literal]) masks, bool)
        val expected = List.tabulate (length masks,
          fn index => if List.exists (equal index) selected then T else F)
        val expected_term = listSyntax.mk_list (expected, bool)
      in
        if aconv (rhs (concl (EVAL actual))) expected_term then ()
        else raise Fail ("HINT pending masks for 0x" ^ Int.fmt StringCvt.HEX encoding)
      end
  in List.app check (List.tabulate (128, I)) end

val branch_progress_simps = [armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def,
                              sail2_state_monadTheory.throwS_def]

fun branch_case_if numbers tac (asms,g) =
  if List.exists (equal (total dispatch_number g) o SOME) numbers then tac (asms,g)
  else ALL_TAC (asms,g)

val modeled_branch_cases = [67,68,69,90,92,94,117,118,1009,1010]
val disabled_branch_cases = [192,193,194,196,203,204,479,699,700,846,1006,1011,1012,1015,1016]

fun branch_encoding_proof formula asms =
  let
    val known = List.filter (fn tm => aconv tm ``w ≠ 0xd503201fw`` orelse
        aconv tm ``0xd503201fw ≠ w`` orelse
        (length (free_vars tm) = 1 andalso tmem ``w:word32`` (free_vars tm) andalso
         not (is_neg tm))) asms
    val simplified = SIMP_CONV bool_ss (List.concat (map (CONJUNCTS o ASSUME) known)) formula
  in if aconv (rhs (concl simplified)) T then EQT_ELIM simplified
     else word_implies known formula
  end

fun branch_contradiction th (asms,g) =
  CONTR_TAC (MP (NOT_ELIM (ASSUME (mk_neg (concl th)))) th) (asms,g)

fun assumption_or_pending (asms,g) =
  let val def = SPEC_ALL asl_branch_exc_sys_pending_def
      val proof = branch_encoding_proof (rhs (concl def)) asms
  in branch_contradiction (EQ_MP (SYM def) proof) (asms,g) end

Triviality hint_pending:
  ((31 >< 12) w : 20 word) = 0xD5032w ∧
  ((4 >< 0) w : word5) = 31w ∧ w ≠ 0xD503201Fw ⇒
  asl_branch_exc_sys_pending w
Proof
  simp[asl_branch_exc_sys_pending_def] >> blastLib.BBLAST_TAC
QED

val shadowed_hint_tac =
  qpat_assum `(w:word32) = _` (fn encoding =>
    qpat_assum `¬(((31 >< 12) w : 20 word) = 0xD5032w ∧ ((4 >< 0) w : word5) = 31w)`
      (fn skipped =>
        let val impossible = PURE_REWRITE_RULE [encoding] skipped
        in CONTR_TAC (EQ_MP (EVAL (concl impossible)) impossible) end))

fun unreachable_pac_hint_tac (asms,g) =
  let val hint_guard =
        ``((31 >< 12) (w:word32) : 20 word) = 0xD5032w ∧ ((4 >< 0) w : word5) = 31w``
  in branch_contradiction (word_implies (word_facts asms) hint_guard) (asms,g) end

fun modeled_branch_tac (asms,g) =
  let val th = SPEC_ALL complete_modeled_branch
      val proof = branch_encoding_proof (fst (dest_imp (concl th))) asms
  in branch_contradiction (MP th proof) (asms,g) end

fun branch_undefined_tac (asms,g) =
  let val outcome = snd (pred_setSyntax.dest_in (dest_neg g))
      val prepared = rand outcome
      val preservation = PART_MATCH (rand o snd o dest_imp) full_write_see prepared
  in (drule_then assume_tac preservation >>
      simp_tac bool_ss [LET_THM] >>
      irule undefined_image_rejects_progress >>
      simp [reject_debug_return, reject_exception_return, reject_hypervisor_monitor_call,
            reject_tme, reject_d128, reject_tstart]) (asms,g)
  end

val branch_modifier_slices = map slice_word [(0,5),(21,2),(11,1),(24,1)]

Triviality pac_pending_selected:
  ((31 >< 25) w : word7) = 0b1101011w ∧
  (((23 >< 11) w : 13 word) = 0b0011111100001w ∨
   ((23 >< 11) w : 13 word) = 0b0001111100001w) ∧
  (word_bit 24 w ∨ ((4 >< 0) w : word5) = 31w) ⇒
  asl_branch_exc_sys_pending w
Proof
  rw[asl_branch_exc_sys_pending_def] >> asm_rewrite_tac[]
QED

fun pac_pending_tac (asms,g) =
  let val no_pending = List.find (can (match_term ``¬asl_branch_exc_sys_pending w``)) asms |> valOf
      val known = List.filter (fn tm =>
        tmem ``w:word32`` (free_vars tm) andalso not (is_neg tm)) asms
      val def = SPEC_ALL pac_pending_selected
      val premise = fst (dest_imp (concl def))
      val th = SIMP_CONV bool_ss (List.concat (map (CONJUNCTS o ASSUME) known)) premise
  in
    if aconv (rhs (concl th)) T then
      CONTR_TAC (MP (NOT_ELIM (ASSUME no_pending)) (MP def (EQT_ELIM th))) (asms,g)
    else FAIL_TAC "PAC encoding premise" (asms,g)
  end

fun pac_branch_tac (asms,g) =
  let
    val is_link = dispatch_number g = 91
    val encoding = if is_link then
      ``((23 >< 11) w : 13 word) = 0b0011111100001w``
      else ``((23 >< 11) w : 13 word) = 0b0001111100001w``
    val link = if is_link then ``1w:word2`` else ``0w:word2``
  in
    (`(w2w (w >>> 24) : word1) = 0w ∧
      (w2w (w >>> 11) : word1) = 1w ∧
      (w2w (w >>> 21) : word2) = ^link ∧ (w2w w : word5) ≠ 31w` by
       (qpat_assum `¬word_bit 24 w` mp_tac >>
        qpat_assum `((4 >< 0) w : word5) ≠ 31w` mp_tac >>
        qpat_assum `_ ∧ ^encoding` (mp_tac o CONJUNCT2) >>
        blastLib.BBLAST_TAC) >>
     simp_tac bool_ss (wordsTheory.SHIFT_ZERO :: LET_THM :: branch_modifier_slices) >>
     branch_undefined_tac >>
     simp [reject_pac_branch_modifier]) (asms,g)
  end

fun branch_prepare_full (asms,g) =
  let
    val outcome = snd (pred_setSyntax.dest_in (dest_neg g))
    val prepared = rand outcome
    val preservation = PART_MATCH (rand o snd o dest_imp) full_write_see prepared
  in (drule_then assume_tac preservation >> simp_tac bool_ss [LET_THM]) (asms,g) end

fun branch_effect_tac th =
  branch_prepare_full >>
  drule_then irule reject_branch_outcome >> irule th >> fs[]

Triviality system_result_fields:
  ((31 >< 19) (w:word32) : 13 word) = 0x1AA5w ⇒
  (w2w (w >>> 21) : word1) = 1w ∧
  (((w2w (w >>> 16) : word3) = 3w ∧ (w2w (w >>> 12) : word4) = 7w ∧
    (w2w (w >>> 8) : word4) = 7w ∧
    ((w2w (w >>> 5) : word3) = 1w ∨ (w2w (w >>> 5) : word3) = 3w)) ⇔
    ((31 >< 5) w : 27 word) = 0x6A95BB9w ∨ ((31 >< 5) w : 27 word) = 0x6A95BBBw)
Proof
  blastLib.BBLAST_TAC
QED

Triviality system_result_reject_fields:
  ((31 >< 19) w : 13 word) = 0x1AA5w ∧ ¬asl_branch_exc_sys_pending w ⇒
  (w2w (w >>> 21) : word1) = 1w ∧
  ¬((w2w (w >>> 16) : word3) = 3w ∧ (w2w (w >>> 12) : word4) = 7w ∧
    (w2w (w >>> 8) : word4) = 7w ∧
    ((w2w (w >>> 5) : word3) = 1w ∨ (w2w (w >>> 5) : word3) = 3w))
Proof
  strip_tac >> drule_then strip_assume_tac system_result_fields >>
  gvs[asl_branch_exc_sys_pending_def]
QED

Triviality msr_imm_reject_fields:
  ((31 >< 19) w : 13 word) = 0x1AA0w ∧ ((15 >< 12) w : word4) = 4w ∧
  ((4 >< 0) w : word5) = 31w ∧ ¬asl_branch_exc_sys_pending w ⇒
  ¬((w2w (w >>> 16) : word3) = 3w ∧
    ((w2w (w >>> 5) : word3) = 1w ∨ (w2w (w >>> 5) : word3) = 2w ∨
     (w2w (w >>> 5) : word3) = 6w ∨ (w2w (w >>> 5) : word3) = 7w))
Proof
  strip_tac >>
  `((18 >< 16) w : word3) = w2w (w >>> 16) ∧
   ((7 >< 5) w : word3) = w2w (w >>> 5)` by blastLib.BBLAST_TAC >>
  gvs[asl_branch_exc_sys_pending_def]
QED

Triviality reject_selected_msr_retry:
  ((28 >< 26) w : word3) = 5w ∧
  ((31 >< 19) w : 13 word) = 0x1AA0w ∧ ((15 >< 12) w : word4) = 4w ∧
  ((4 >< 0) w : word5) = 31w ∧ ¬asl_branch_exc_sys_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = 703 ∧
  (op2 = 0w ∨ op2 = 1w ∨ op2 = 2w) ∧ branch_decode_progress w res z ⇒
  (res,z) ∉ decode_msr_imm_aarch64_instrs_system_register_cpsr op2 crm 0w a
Proof
  DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `w ≠ 0xd500403fw` by fs[asl_branch_exc_sys_pending_def] >>
  `arm64_asl_config a` by fs[arm64_asl_full_def] >>
  `ExecuteA64 w a = {(Ex (Throw (Error_Undefined ())),a)}` by
    (simp[asl_execute_decode_config, asl_dispatch_branch_exc_sys] >>
     irule retry_msr_immediate_no_value >> simp[]) >>
  drule_then (fn th => PURE_REWRITE_TAC [th]) msr_immediate_see >>
  strip_tac >>
  gvs (branch_decode_progress_def :: asl_decode_progress_def :: branch_progress_simps)
QED

val branch_system_fields = LET_THM :: map slice_word [(0,5),(5,3),(8,4),(12,4),(16,3),(21,1)]

val branch_system_result_tac =
  drule_all_then strip_assume_tac system_result_reject_fields >>
  simp_tac bool_ss branch_system_fields >>
  asm_rewrite_tac [] >> branch_effect_tac reject_sysl

val branch_msr_immediate_tac =
  qpat_assum `((31 >< 19) w : 13 word) = 0x1AA0w ∧ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  drule_all_then assume_tac msr_imm_reject_fields >>
  simp_tac bool_ss branch_system_fields >>
  Cases_on `(w2w (w >>> 16) : word3) = 0w ∧
      ((w2w (w >>> 5) : word3) = 0w ∨ (w2w (w >>> 5) : word3) = 1w ∨
       (w2w (w >>> 5) : word3) = 2w)`
  >- (gvs[] >> branch_prepare_full >>
      irule reject_selected_msr_retry >>
      simp[armv9_typesTheory.SEE_ref_def, combinTheory.APPLY_UPDATE_THM] >>
      qexists_tac `w` >> simp[]) >>
  branch_effect_tac reject_msr_immediate_fields

Triviality branch_exc_sys_dispatch:
  ∀w pc asl res z.
    ((28 >< 26) w : word3) = 5w ∧
    ¬asl_branch_exc_sys_pending w ∧ ¬asl_complete_word w ∧ arm64_asl_full asl ∧
    SEE_ref.read_from asl.regstate = -1 ∧ branch_decode_progress w res z ⇒
    (res,z) ∈ DecodeA64_BranchExcSys pc w asl ⇒ F
Proof
  rpt gen_tac >> strip_tac >>
  `asl_decode_progress res` by metis_tac[branch_decode_progress_def, asl_decode_progress_def] >>
  rewrite_tac [armv9_p31Theory.DecodeA64_BranchExcSys_def,
               sail2_concurrency_interfaceTheory.bind_def] >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) [asl_decode_clause] >>
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) dispatch_slice_simps >>
  rpt dispatch_once >>
  simp_tac (srw_ss()) branch_progress_simps >>
  branch_case_if modeled_branch_cases modeled_branch_tac >>
  branch_case_if [104] (ASM_CASES_TAC ``(w:word32) = 0xd503201fw`` >- modeled_branch_tac >>
    `asl_branch_exc_sys_pending w` suffices_by simp[] >>
    irule hint_pending >> fs[]) >>
  branch_case_if [91,93]
    (ASM_CASES_TAC ``word_bit 24 (w:word32)``
     >- pac_pending_tac >>
     ASM_CASES_TAC ``((4 >< 0) (w:word32) : word5) = 31w``
     >- pac_pending_tac >> pac_branch_tac) >>
  branch_case_if [105,106,107,108,109,110,111,112] shadowed_hint_tac >>
  branch_case_if [712,714] unreachable_pac_hint_tac >>
  branch_case_if [63,65,66,70,95,97,98,99,100,101,102,103] assumption_or_pending >>
  branch_case_if [123,124,195,197,198,483,701,702,768,1004] assumption_or_pending >>
  branch_case_if [1028,1029,1030,1033] assumption_or_pending >>
  branch_case_if [96] (branch_effect_tac reject_brk) >>
  branch_case_if [478] (branch_effect_tac reject_hlt_outcomes) >>
  branch_case_if [999] (branch_effect_tac reject_svc) >>
  branch_case_if [1005] branch_system_result_tac >>
  branch_case_if [703] branch_msr_immediate_tac >>
  branch_case_if disabled_branch_cases branch_undefined_tac >>
  gvs (asl_decode_progress_def :: branch_progress_simps) >>
  Cases_on `e` >> gvs[]
QED

Theorem asl_complete_branch_exc_sys:
  ∀w. ((28 >< 26) w : word3) = 5w ∧ ¬asl_branch_exc_sys_pending w ⇒
      asl_complete_word w
Proof
  rpt strip_tac >>
  CCONTR_TAC >>
  `∀asl t. arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ⇒
    (Value (),t) ∉ asl_execute w asl` suffices_by
    metis_tac[asl_complete_word_of_no_value] >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  `arm64_asl_config asl` by fs[arm64_asl_full_def] >>
  drule_all_then strip_assume_tac decode_execute_progress >>
  imp_res_tac asl_dispatch_branch_exc_sys >>
  fs[] >>
  metis_tac[branch_exc_sys_dispatch, branch_decode_progress_def]
QED

Triviality asl_complete_word_of_group_rejection:
  (∀pc. DecodeA64 pc w = decoder pc w) ∧
  (∀pc a res z. arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
     branch_decode_progress w res z ⇒ (res,z) ∉ decoder pc w a) ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_no_value >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  `arm64_asl_config asl` by fs[arm64_asl_full_def] >>
  drule_all_then strip_assume_tac decode_execute_progress >>
  metis_tac[branch_decode_progress_def]
QED

Triviality asl_complete_word_of_load_store_progress_rejection:
  word_bit 27 w ∧ ¬word_bit 25 w ∧
  (∀pc asl res z. arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ∧
     branch_decode_progress w res z ⇒ (res,z) ∉ DecodeA64_LoadStore pc w asl) ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_group_rejection >>
  qexists_tac `DecodeA64_LoadStore` >>
  metis_tac[asl_dispatch_load_store]
QED

Triviality asl_complete_word_of_load_store_rejection:
  word_bit 27 w ∧ ¬word_bit 25 w ∧
  (∀pc asl res z. arm64_asl_full asl ∧ SEE_ref.read_from asl.regstate = -1 ∧
     asl_decode_progress res ⇒ (res,z) ∉ DecodeA64_LoadStore pc w asl) ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_load_store_progress_rejection >>
  metis_tac[branch_decode_progress_def, asl_decode_progress_def]
QED

Theorem asl_complete_load_store_literal:
  w && 0x3b000000w = 0x18000000w ⇒ asl_complete_word w
Proof
  strip_tac >> Cases_on `word_bit 26 w ∧ (w2w (w >>> 30) : word2) = 3w`
  >- (irule asl_complete_word_of_load_store_rejection >>
      `word_bit 27 w ∧ ¬word_bit 25 w` by
        (qpat_assum `w && 0x3b000000w = 0x18000000w` mp_tac >> blastLib.BBLAST_TAC) >>
      metis_tac[asl_load_store_literal_rejects]) >>
  irule asl_complete_word_of_sim >>
  qexists_tac `LoadLiteral (word_bit 26 w) (w2w (w >>> 30)) (w2w w) (w2w (w >>> 5))` >>
  conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
  irule decode_load_store_literal >> metis_tac[]
QED

Theorem asl_complete_load_store_pair:
  word_bit 27 w ∧ ¬word_bit 25 w ∧ ((29 >< 28) w : word2) = 2w ∧
  ¬asl_load_store_pair_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  qabbrev_tac `mode = if word_bit 24 w then if word_bit 23 w then PreIndex else Offset
                      else if word_bit 23 w then PostIndex else NonTemporal` >>
  Cases_on `pair_ok (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w)
                     mode (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5))`
  >- (`(w:word32) && 0x3a000000w = 0x28000000w` by
        (qpat_assum `((29 >< 28) w : word2) = 2w` mp_tac >>
         qpat_assum `word_bit 27 w` mp_tac >>
         qpat_assum `¬word_bit 25 w` mp_tac >> blastLib.BBLAST_TAC) >>
      irule asl_complete_word_of_sim >>
      qexists_tac `MemPair (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w) mode
                      (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5)) (w2w (w >>> 15))` >>
      conj_tac
      >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_pair >> fs[Abbr`mode`]) >>
  irule asl_complete_word_of_load_store_rejection >>
  fs[Abbr`mode`] >>
  metis_tac[asl_load_store_pair_rejects]
QED

Theorem asl_complete_load_store_multi:
  w && 0xbf000000w = 0x0c000000w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `w && 0xbf200000w = 0x0c000000w ∧
    multi_ok (word_bit 30 w) (w2w (w >>> 12)) (w2w (w >>> 10)) ∧
    (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w)`
  >- (irule asl_complete_word_of_sim >>
      qexists_tac `MemMulti (word_bit 30 w) (word_bit 22 w) (word_bit 23 w)
                     (w2w (w >>> 16)) (w2w (w >>> 12)) (w2w (w >>> 10))
                     (w2w w) (w2w (w >>> 5))` >>
      conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_multi >> fs[]) >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0xbf000000w = 0x0c000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_multi_rejects]
QED

Theorem asl_complete_load_store_lane:
  w && 0xbf000000w = 0x0d000000w ∧
  w && 0xbffffc00w ≠ 0x0d418400w ∧ w && 0xbffffc00w ≠ 0x0d018400w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  Cases_on `lane_ok (word_bit 22 w) (w2w (w >>> 13)) (word_bit 12 w) (w2w (w >>> 10)) ∧
    (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w)`
  >- (irule asl_complete_word_of_sim >>
      qexists_tac `MemLane (word_bit 30 w) (word_bit 22 w) (word_bit 23 w)
                     (w2w (w >>> 16)) (word_bit 21 w) (w2w (w >>> 13)) (word_bit 12 w)
                     (w2w (w >>> 10)) (w2w w) (w2w (w >>> 5))` >>
      conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_lane >> fs[]) >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0xbf000000w = 0x0d000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_lane_rejects]
QED

Theorem asl_complete_load_store_scaled:
  w && 0x3b000000w = 0x39000000w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))`
  >- (irule asl_complete_word_of_sim >>
      qexists_tac `MemImm (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
                     (w2w w) (w2w (w >>> 5)) (Scaled (w2w (w >>> 10)))` >>
      conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_scaled >> fs[]) >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3b000000w = 0x39000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_scaled_rejects]
QED

Theorem asl_complete_load_store_register:
  w && 0x3b200c00w = 0x38200800w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
            word_bit 1 (w2w (w >>> 13) : word3)`
  >- (irule asl_complete_word_of_sim >>
      qexists_tac `MemReg (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
                     (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16))
                     (w2w (w >>> 13)) (word_bit 12 w)` >>
      conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_register >> fs[]) >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3b200c00w = 0x38200800w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_register_rejects]
QED

Theorem asl_complete_load_store_unscaled:
  w && 0x3b200000w = 0x38000000w ∧ ¬asl_load_store_single_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  qabbrev_tac `mode = if word_bit 11 w then if word_bit 10 w then PreIndex else Unprivileged
                      else if word_bit 10 w then PostIndex else Offset` >>
  Cases_on `mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
    (word_bit 26 w ⇒ mode ≠ Unprivileged) ∧
    (is_prefetch (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇒ mode = Offset) ∧
    (¬word_bit 26 w ⇒ writeback_ok mode (w2w (w >>> 5)) (w2w w))`
  >- (irule asl_complete_word_of_sim >>
      qexists_tac `MemImm (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
                     (w2w w) (w2w (w >>> 5)) (Unscaled mode (w2w (w >>> 12)))` >>
      conj_tac >- (irule asl_mem_sim_full >> simp[asl_mem_instr_def]) >>
      irule decode_load_store_unscaled >> fs[Abbr`mode`]) >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3b200000w = 0x38000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  FULL_SIMP_TAC bool_ss [Abbr`mode`] >>
  metis_tac[asl_load_store_unscaled_rejects]
QED

Theorem asl_complete_load_store_exclusive:
  w && 0x3e000000w = 0x08000000w ∧ ¬asl_load_store_exclusive_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3e000000w = 0x08000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_exclusive_rejects]
QED

Theorem asl_complete_load_store_atomic:
  w && 0x3b200000w = 0x38200000w ∧ ((11 >< 10) w : word2) ≠ 2w ∧
  ¬asl_load_store_atomic_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3b200000w = 0x38200000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_atomic_rejects]
QED

Theorem asl_complete_load_store_structure_reserved:
  w && 0xbe000000w = 0x8c000000w ⇒ asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0xbe000000w = 0x8c000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_structure_reserved]
QED

Theorem asl_complete_load_store_ordered:
  w && 0x3b000000w = 0x19000000w ∧ w && 0x3b200c00w ≠ 0x19000400w ∧
  ¬asl_load_store_ordered_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_load_store_rejection >>
  `word_bit 27 w ∧ ¬word_bit 25 w` by
    (qpat_assum `w && 0x3b000000w = 0x19000000w` mp_tac >> blastLib.BBLAST_TAC) >>
  metis_tac[asl_load_store_ordered_rejects]
QED

Triviality load_store_groups:
  word_bit 27 (w:word32) ∧ ¬word_bit 25 w ⇒
  ((29 >< 28) w : word2) = 2w ∨
  w && 0x3b000000w = 0x18000000w ∨
  w && 0xbf000000w = 0x0c000000w ∨ w && 0xbf000000w = 0x0d000000w ∨
  w && 0xbe000000w = 0x8c000000w ∨ w && 0x3e000000w = 0x08000000w ∨
  w && 0x3b000000w = 0x39000000w ∨
  w && 0x3b200000w = 0x38000000w ∨
  w && 0x3b200c00w = 0x38200800w ∨
  (w && 0x3b200000w = 0x38200000w ∧ ((11 >< 10) w : word2) ≠ 2w) ∨
  (w && 0x3b000000w = 0x19000000w ∧ w && 0x3b200c00w ≠ 0x19000400w) ∨
  w && 0x3b200c00w = 0x19000400w
Proof
  blastLib.BBLAST_TAC
QED

Definition asl_load_store_pending_def:
  asl_load_store_pending w ⇔
    asl_load_store_pair_pending w ∨ asl_load_store_single_pending w ∨
    asl_load_store_exclusive_pending w ∨ asl_load_store_atomic_pending w ∨
    asl_load_store_ordered_pending w ∨ asl_load_store_mops_pending w
End

Theorem asl_complete_load_store:
  ∀w. word_bit 27 w ∧ ¬word_bit 25 w ∧ ¬asl_load_store_pending w ⇒
      asl_complete_word w
Proof
  simp_tac bool_ss [asl_load_store_pending_def, DE_MORGAN_THM] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac load_store_groups >|
  [
    metis_tac[asl_complete_load_store_pair],
    metis_tac[asl_complete_load_store_literal],
    metis_tac[asl_complete_load_store_multi],
    irule asl_complete_load_store_lane >> fs[asl_load_store_ordered_pending_def],
    metis_tac[asl_complete_load_store_structure_reserved],
    metis_tac[asl_complete_load_store_exclusive],
    metis_tac[asl_complete_load_store_scaled],
    metis_tac[asl_complete_load_store_unscaled],
    metis_tac[asl_complete_load_store_register],
    metis_tac[asl_complete_load_store_atomic],
    metis_tac[asl_complete_load_store_ordered],
    irule asl_complete_word_of_load_store_progress_rejection >>
    metis_tac[asl_load_store_mops_rejects]
  ]
QED

Triviality asl_complete_word_of_fpsimd_rejection:
  ((27 >< 25) w : word3) = 7w ∧
  (∀pc a res z. arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
     asl_decode_progress res ⇒ (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a) ⇒
  asl_complete_word w
Proof
  strip_tac >>
  irule asl_complete_word_of_group_rejection >>
  qexists_tac `DecodeA64_DataProcFPSIMD` >>
  metis_tac[asl_dispatch_fpsimd, branch_decode_progress_def, asl_decode_progress_def]
QED

fun complete_fpsimd_rejection reject (asms,g) =
  let
    val known = List.filter (can (wordsSyntax.dest_word_and o lhs)) asms
    val family = word_implies known ``((27 >< 25) (w:word32) : word3) = 7w``
  in
    (assume_tac family >> irule asl_complete_word_of_fpsimd_rejection >>
     metis_tac[reject]) (asms,g)
  end

Theorem asl_complete_fpsimd_three_same:
  w && 0x8f200400w = 0x0e200400w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_three_same_fp_pending w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `three_same_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 11))`
  >- metis_tac (decode_fpsimd_three_same :: asl_complete_word_of_sim ::
                full_simulations asl_sim_simd_three_same) >>
  complete_fpsimd_rejection asl_fpsimd_three_same_rejects
QED

Theorem asl_complete_fpsimd_fhm:
  w && 0xbfe0fc00w ∈ {0x0e20ec00w; 0x2e20cc00w; 0x0ea0ec00w; 0x2ea0cc00w} ⇒
  asl_complete_word w
Proof
  strip_tac >> irule asl_complete_fpsimd_three_same >>
  pop_assum mp_tac >>
  simp_tac bool_ss [asl_fpsimd_three_same_fp_pending_def,
    pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  blastLib.BBLAST_TAC
QED

Theorem asl_complete_fpsimd_three_different:
  w && 0x8f200c00w = 0x0e200000w ∧ w && 0x50000000w ≠ 0x10000000w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `three_different_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 11))`
  >- metis_tac (decode_fpsimd_three_different :: asl_complete_word_of_sim ::
                full_simulations asl_sim_simd_three_different) >>
  complete_fpsimd_rejection asl_fpsimd_three_different_rejects
QED

Theorem asl_complete_fpsimd_two_misc:
  w && 0x8f3e0c00w = 0x0e200800w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_two_misc_fp_pending w ∧
  ¬asl_fpsimd_bf16_pending w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `two_misc_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12))`
  >- metis_tac (decode_fpsimd_two_misc :: asl_complete_word_of_sim ::
                full_simulations asl_sim_simd_two_misc) >>
  complete_fpsimd_rejection asl_fpsimd_two_misc_rejects
QED

Theorem asl_complete_fpsimd_across:
  w && 0x8f3e0c00w = 0x0e300800w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_reduce_fp_pending w ∧
  ¬asl_fpsimd_fp16_pending w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `across_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12))`
  >- metis_tac (decode_fpsimd_across :: asl_complete_word_of_sim ::
                full_simulations asl_sim_simd_across) >>
  complete_fpsimd_rejection asl_fpsimd_across_rejects
QED

Theorem asl_complete_fpsimd_fp16_misc:
  w && 0x8f3e0c00w = 0x0e380800w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_fp16_pending w ⇒ asl_complete_word w
Proof
  strip_tac >>
  complete_fpsimd_rejection asl_fpsimd_fp16_misc_rejects
QED

Theorem asl_complete_fpsimd_aes:
  w && 0xfffffc00w = aes_base op ⇒ asl_complete_word w
Proof
  metis_tac (decode_fpsimd_aes :: asl_complete_word_of_sim :: full_simulations asl_sim_aes)
QED

Theorem asl_complete_fpsimd_sha_two:
  w && 0xfffe0c00w = 0x5e280800w ∧ (w2w (w >>> 12) : word5) <+ 3w ⇒
  asl_complete_word w
Proof
  metis_tac (decode_fpsimd_sha_two :: asl_complete_word_of_sim :: full_simulations asl_sim_sha_two)
QED

Theorem asl_complete_fpsimd_crypto:
  w && 0x8f200c00w = 0x0e200800w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  w && 0x001e0000w ≠ 0w ∧ w && 0x001e0000w ≠ 0x00100000w ∧
  w && 0x001e0000w ≠ 0x00180000w ⇒ asl_complete_word w
Proof
  strip_tac >>
  Cases_on `w && 0xfffffc00w ∈
    {0x4e284800w; 0x4e285800w; 0x4e286800w; 0x4e287800w;
     0x5e280800w; 0x5e281800w; 0x5e282800w}`
  >- (pop_assum mp_tac >> simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >> strip_tac >|
      [metis_tac[asl_complete_fpsimd_aes, aes_base_def],
       metis_tac[asl_complete_fpsimd_aes, aes_base_def],
       metis_tac[asl_complete_fpsimd_aes, aes_base_def],
       metis_tac[asl_complete_fpsimd_aes, aes_base_def],
       irule asl_complete_fpsimd_sha_two >> pop_assum mp_tac >> blastLib.BBLAST_TAC,
       irule asl_complete_fpsimd_sha_two >> pop_assum mp_tac >> blastLib.BBLAST_TAC,
       irule asl_complete_fpsimd_sha_two >> pop_assum mp_tac >> blastLib.BBLAST_TAC]) >>
  complete_fpsimd_rejection asl_fpsimd_crypto_rejects
QED

Triviality fpsimd_b21_groups:
  ((27 >< 25) (w:word32) : word3) = 7w ∧ ¬word_bit 31 w ∧ ¬word_bit 24 w ∧
  word_bit 21 w ∧ ¬(word_bit 28 w ∧ ¬word_bit 30 w) ⇒
  w && 0x50000000w ≠ 0x10000000w ∧
  (w && 0x8f200400w = 0x0e200400w ∨
   w && 0x8f200c00w = 0x0e200000w ∨
   w && 0x8f3e0c00w = 0x0e200800w ∨
   w && 0x8f3e0c00w = 0x0e300800w ∨
   w && 0x8f3e0c00w = 0x0e380800w ∨
   w && 0x8f200c00w = 0x0e200800w ∧
     w && 0x001e0000w ≠ 0w ∧ w && 0x001e0000w ≠ 0x00100000w ∧
     w && 0x001e0000w ≠ 0x00180000w)
Proof
  blastLib.BBLAST_TAC
QED

Definition asl_fpsimd_b21_pending_def:
  asl_fpsimd_b21_pending w ⇔
    asl_fpsimd_three_same_fp_pending w ∨ asl_fpsimd_two_misc_fp_pending w ∨
    asl_fpsimd_reduce_fp_pending w ∨ asl_fpsimd_fp16_pending w ∨ asl_fpsimd_bf16_pending w
End

Theorem asl_complete_fpsimd_b21:
  ∀w. ((27 >< 25) w : word3) = 7w ∧ ¬word_bit 31 w ∧ ¬word_bit 24 w ∧
      word_bit 21 w ∧ ¬(word_bit 28 w ∧ ¬word_bit 30 w) ∧
      ¬asl_fpsimd_b21_pending w ⇒
      asl_complete_word w
Proof
  gen_tac >> strip_tac >>
  qpat_x_assum `¬asl_fpsimd_b21_pending w` mp_tac >>
  simp_tac bool_ss [asl_fpsimd_b21_pending_def, DE_MORGAN_THM] >>
  strip_tac >>
  drule_all_then strip_assume_tac fpsimd_b21_groups >|
  [metis_tac[asl_complete_fpsimd_three_same],
   metis_tac[asl_complete_fpsimd_three_different],
   metis_tac[asl_complete_fpsimd_two_misc],
   metis_tac[asl_complete_fpsimd_across],
   metis_tac[asl_complete_fpsimd_fp16_misc],
   metis_tac[asl_complete_fpsimd_crypto]]
QED

Definition asl_fpsimd_rest_pending_def:
  asl_fpsimd_rest_pending w ⇔
    asl_fpsimd_scalar_pending w ∨ asl_fpsimd_three_extra_pending w ∨
    asl_fpsimd_element_fp_pending w ∨ asl_fpsimd_immediate_fp_pending w
End

Triviality fpsimd_rest_groups:
  ((27 >< 25) (w:word32) : word3) = 7w ∧
  ¬(¬word_bit 31 w ∧ ¬word_bit 24 w ∧ word_bit 21 w ∧
    ¬(word_bit 28 w ∧ ¬word_bit 30 w)) ⇒
  w && 0x50000000w = 0x10000000w ∨
    w && 0x50000000w ≠ 0x10000000w ∧
    (w && 0x80000000w = 0x80000000w ∨
     w && 0x8f200400w = 0x0e000000w ∨ w && 0x8f200400w = 0x0e000400w ∨
     w && 0x8f000400w = 0x0f000000w ∨ w && 0x8f000400w = 0x0f000400w)
Proof
  blastLib.BBLAST_TAC
QED

fun complete_fpsimd_with_sim rejection =
  Cases_on `∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i` >-
    metis_tac[asl_complete_word_of_sim] >>
  irule asl_complete_word_of_fpsimd_rejection >>
  metis_tac[rejection]

Triviality complete_fpsimd_element:
  ((27 >< 25) w : word3) = 7w ∧ w && 0x8f000400w = 0x0f000000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧ ¬asl_fpsimd_element_fp_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  Cases_on `by_element_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12))`
  >- metis_tac[decode_fpsimd_element, asl_sim_simd_by_element, asl_complete_word_of_sim] >>
  irule asl_complete_word_of_fpsimd_rejection >>
  metis_tac[asl_fpsimd_element_rejects]
QED

Triviality complete_fpsimd_immediate:
  ((27 >< 25) w : word3) = 7w ∧ w && 0x8f000400w = 0x0f000400w ∧
  w && 0x50000000w ≠ 0x10000000w ∧ ¬asl_fpsimd_immediate_fp_pending w ⇒
  asl_complete_word w
Proof
  strip_tac >>
  Cases_on `w && 0x9ff80c00w = 0x0f000400w ∧
    ¬(word_bit 29 w ∧ w && 0xf000w = 0xf000w ∧ ¬word_bit 30 w)`
  >- metis_tac[decode_fpsimd_modified_immediate, asl_complete_word_of_sim] >>
  Cases_on `¬word_bit 23 w ∧
    simd_shift_imm_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 19)) (w2w (w >>> 11))`
  >- (`w && 0x9ff80c00w ≠ 0x0f000400w` by
       (fs[simd_shift_imm_ok_def, LET_THM] >>
        qpat_x_assum `(w2w (w >>> 19):word4) ≠ 0w` mp_tac >> blastLib.BBLAST_TAC) >>
      metis_tac[decode_fpsimd_shift_immediate, asl_complete_word_of_sim]) >>
  irule asl_complete_word_of_group_rejection >>
  qexists_tac `DecodeA64_DataProcFPSIMD` >>
  metis_tac[asl_dispatch_fpsimd, asl_fpsimd_immediate_rejects]
QED

Theorem asl_complete_fpsimd_rest:
  ∀w. ((27 >< 25) w : word3) = 7w ∧
      ¬(¬word_bit 31 w ∧ ¬word_bit 24 w ∧ word_bit 21 w ∧
        ¬(word_bit 28 w ∧ ¬word_bit 30 w)) ∧
      ¬asl_fpsimd_rest_pending w ⇒ asl_complete_word w
Proof
  gen_tac >> strip_tac >>
  qpat_x_assum `¬asl_fpsimd_rest_pending w` mp_tac >>
  simp_tac bool_ss [asl_fpsimd_rest_pending_def, DE_MORGAN_THM] >>
  strip_tac >>
  drule_all_then strip_assume_tac fpsimd_rest_groups >|
    [complete_fpsimd_with_sim asl_fpsimd_scalar_rejects,
     complete_fpsimd_with_sim asl_fpsimd_high_crypto_rejects,
     complete_fpsimd_with_sim asl_fpsimd_low_transfer_rejects,
     complete_fpsimd_with_sim asl_fpsimd_copy_rejects,
     metis_tac[complete_fpsimd_element],
     metis_tac[complete_fpsimd_immediate]]
QED

Definition asl_fpsimd_pending_def:
  asl_fpsimd_pending w ⇔ asl_fpsimd_b21_pending w ∨ asl_fpsimd_rest_pending w
End

Theorem asl_complete_fpsimd:
  ∀w. ((27 >< 25) w : word3) = 7w ∧ ¬asl_fpsimd_pending w ⇒ asl_complete_word w
Proof
  simp_tac bool_ss [asl_fpsimd_pending_def, DE_MORGAN_THM] >>
  rpt strip_tac >>
  Cases_on `¬word_bit 31 w ∧ ¬word_bit 24 w ∧ word_bit 21 w ∧
    ¬(word_bit 28 w ∧ ¬word_bit 30 w)` >>
  metis_tac[asl_complete_fpsimd_b21, asl_complete_fpsimd_rest]
QED

Definition asl_pending_def:
  asl_pending (w:word32) ⇔
    ((27 >< 25) w : word3) = 5w ∧ asl_dataproc_reg_pending w ∨
    ((28 >< 26) w : word3) = 5w ∧ asl_branch_exc_sys_pending w ∨
    word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_pending w ∨
    ((27 >< 25) w : word3) = 7w ∧ asl_fpsimd_pending w
End

Triviality decode_a64_groups:
  ((28 >< 25) (w:word32) : word4) ∈ {0w; 1w; 2w; 3w} ∨
  ((28 >< 26) w : word3) = 4w ∨ ((28 >< 26) w : word3) = 5w ∨
  ((27 >< 25) w : word3) = 5w ∨ word_bit 27 w ∧ ¬word_bit 25 w ∨
  ((27 >< 25) w : word3) = 7w
Proof
  simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  blastLib.BBLAST_TAC
QED

Theorem asl_complete_outside_pending:
  ∀w. ¬asl_pending w ⇒ asl_complete_word w
Proof
  gen_tac >> DISCH_TAC >>
  strip_assume_tac (Q.INST [`w` |-> `w`] decode_a64_groups) >|
    [metis_tac[asl_complete_top_unallocated], metis_tac[asl_complete_dataproc_imm],
     metis_tac[asl_pending_def, asl_complete_branch_exc_sys],
     metis_tac[asl_pending_def, asl_complete_dataproc_reg],
     metis_tac[asl_pending_def, asl_complete_load_store],
     metis_tac[asl_pending_def, asl_complete_fpsimd]]
QED

val encoding_types = [``:bit_op``, ``:cssc_unary``, ``:mem_immediate``, ``:index_mode``,
                      ``:aes_op``, ``:simd_transfer``, ``:arm_fp_unary``, ``:arm_fp_binary``]

fun split_encoding_fields (asms,g) =
  let val field = List.find (fn v => mem (type_of v) encoding_types) (free_vars g) |> valOf
  in Cases_on `^field` (asms,g) end
  handle Option => NO_TAC (asms,g)

fun select_encoded_pending selector (asms,g) =
  case total (find_term (can (match_term selector))) g of
    SOME test => simp_tac bool_ss [QCONV blastLib.BBLAST_CONV test] (asms,g)
  | NONE => ALL_TAC (asms,g)

fun encoding_bits tm =
  if wordsSyntax.is_word_literal tm then
    (0wxffffffff, Word.fromInt (wordsSyntax.uint_of_word tm))
  else if wordsSyntax.is_word_or tm then
    let
      val (l,r) = wordsSyntax.dest_word_or tm
      val (ml,vl) = encoding_bits l
      val (mr,vr) = encoding_bits r
      val value = Word.orb (vl,vr)
    in (Word.orb (value, Word.andb (ml,mr)),value) end
  else if wordsSyntax.is_word_lsl tm then
    let val (w,n) = wordsSyntax.dest_word_lsl tm
        val shift = Word.fromInt (numSyntax.int_of_term n)
        val (m,v) = encoding_bits w
    in (Word.andb (0wxffffffff,Word.orb (Word.<< (m,shift), Word.- (Word.<< (0w1,shift),0w1))),
        Word.andb (0wxffffffff,Word.<< (v,shift))) end
  else if wordsSyntax.is_w2w tm then
    let val width = Word.fromInt (fcpSyntax.dest_int_numeric_type (wordsSyntax.dim_of (rand tm)))
        val high = Word.- (0wx100000000, Word.<< (0w1,width))
    in (high,0w0) end
  else if is_cond tm then
    let val (_,y,n) = dest_cond tm
        val (my,vy) = encoding_bits y
        val (mn,vn) = encoding_bits n
        val common = Word.andb (Word.andb (my,mn), Word.notb (Word.xorb (vy,vn)))
    in (common,Word.andb (common,vy)) end
  else (0w0,0w0)

fun prove_masked_exclusion def =
  let
    val predicate = rator (lhs (concl (SPEC_ALL def)))
    val excluded = mk_neg (mk_comb (predicate, ``w:word32``))
    val expanded = SIMP_CONV bool_ss
      [def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] excluded
  in fn (asms,g) =>
    let
      val arg = rand (dest_neg g)
      val (mask,bits) = encoding_bits arg
      fun literal x = wordsSyntax.mk_n2w (numSyntax.term_of_int (Word.toInt x), ``:32``)
      val fixed = ``(w:word32) && ^(literal mask) = ^(literal bits)``
      val fact = word_implies [fixed] (rhs (concl expanded))
      val proof = DISCH fixed (EQ_MP (SYM expanded) fact)
      val inst = [``w:word32`` |-> arg]
    in ACCEPT_TAC (MP (INST inst proof) (word_implies [] (subst inst fixed))) (asms,g) end
  end

fun numeral_word_comparison tm =
  let
    val equality = is_eq tm
    val (left,right) = if equality then dest_eq tm else numSyntax.dest_less tm
    val word = wordsSyntax.dest_w2n left
    val literal = wordsSyntax.mk_n2w (right, wordsSyntax.dim_of word)
    val value = EVAL (wordsSyntax.mk_w2n literal)
    val rewrite = if equality then wordsTheory.w2n_11 else GSYM wordsTheory.WORD_LO
  in
    if numSyntax.is_numeral right andalso aconv (rhs (concl value)) right
    then (RAND_CONV (K (SYM value)) THENC REWR_CONV (SPEC_ALL rewrite)) tm
    else raise UNCHANGED
  end handle HOL_ERR _ => raise UNCHANGED

val word_numeral_guards = CONV_TAC (QCONV (DEPTH_CONV numeral_word_comparison))

Triviality three_same_opcode_range:
  three_same_ok scalar q u sz opc ⇒ ¬(word_bit 4 opc ∧ word_bit 3 opc)
Proof
  simp_tac bool_ss [three_same_ok_def, LET_THM, listTheory.MEM] >>
  word_numeral_guards >>
  blastLib.BBLAST_TAC
QED

Triviality three_same_pending_opcode:
  asl_fpsimd_three_same_fp_pending w ⇒ word_bit 15 w ∧ word_bit 14 w
Proof
  simp_tac bool_ss
    [asl_fpsimd_three_same_fp_pending_def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  blastLib.BBLAST_TAC
QED

val reject_fp_opcode =
  DISCH_THEN (mp_tac o MATCH_MP three_same_pending_opcode) >>
  drule_then mp_tac three_same_opcode_range >>
  blastLib.BBLAST_TAC

Triviality scalar_pending_selector:
  asl_fpsimd_scalar_pending w ⇒ word_bit 28 w ∧ ¬word_bit 30 w
Proof
  simp_tac bool_ss
    [asl_fpsimd_scalar_pending_def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  blastLib.BBLAST_TAC
QED

Triviality scalar_encoding_requires_q:
  (three_same_ok T F u sz opc ⇔ F) ∧
  (two_misc_ok T F u sz opc ⇔ F) ∧
  (across_ok T F u sz opc ⇔ F) ∧
  (three_different_ok T F u sz opc ⇔ F) ∧
  (by_element_ok T F u sz elem_opc ⇔ F) ∧
  (simd_shift_imm_ok T F u immh opc ⇔ F) ∧
  (three_extension_ok T F u sz opc ⇔ F) ∧
  (simd_copy_ok T F u imm5 imm4 ⇔ F)
Proof
  simp[three_same_ok_def, two_misc_ok_def, across_ok_def, three_different_ok_def,
       by_element_ok_def, simd_shift_imm_ok_def, three_extension_ok_def, simd_copy_ok_def,
       LET_THM]
QED

val reject_scalar_selector =
  DISCH_THEN (mp_tac o MATCH_MP scalar_pending_selector) >>
  CONV_TAC (LAND_CONV (QCONV blastLib.BBLAST_CONV)) >>
  strip_tac >>
  fs[scalar_encoding_requires_q] >>
  NO_TAC

val encoded_word_blast =
  CONV_TAC (blastLib.BBLAST_CONV_WITH_PROFILES
    (blastLib.WORD_SIMP_CONV_WITH_CANCEL simpLib.empty_ssfrag) I)

Triviality disj_as_reverse_imp:
  p ∨ q ⇔ (¬q ⇒ p)
Proof
  Cases_on `q` >> simp[]
QED

fun expose_pending_conjunction (goal as (_,g)) =
  let val (l,r) = dest_disj g in
    if is_conj l then CONV_TAC (REWR_CONV (SPEC_ALL disj_as_reverse_imp)) goal
    else if is_conj r then CONV_TAC (REWR_CONV (SPEC_ALL disj_as_imp)) goal
    else NO_TAC goal
  end

fun reject_encoded_component def =
  let
    val predicate = rator (lhs (concl (SPEC_ALL def)))
    val masked_exclusion = prove_masked_exclusion def
    val selector_exclusion =
      if same_const predicate ``asl_fpsimd_three_same_fp_pending`` then reject_fp_opcode
      else if same_const predicate ``asl_fpsimd_scalar_pending`` then reject_scalar_selector
      else NO_TAC
    val unfold = simp_tac bool_ss
      [def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY, DE_MORGAN_THM]
  in
    (predicate, selector_exclusion ORELSE masked_exclusion ORELSE
      (unfold >> rpt (DISCH_TAC ORELSE CONJ_TAC ORELSE expose_pending_conjunction)))
  end

val encoded_pending_proofs = map reject_encoded_component
  [asl_dataproc_reg_pending_def, asl_branch_exc_sys_pending_def,
   asl_load_store_pair_pending_def, asl_load_store_single_pending_def,
   asl_load_store_exclusive_pending_def, asl_load_store_atomic_pending_def,
   asl_load_store_ordered_pending_def, asl_load_store_mops_pending_def,
   asl_fpsimd_three_same_fp_pending_def, asl_fpsimd_two_misc_fp_pending_def,
   asl_fpsimd_reduce_fp_pending_def, asl_fpsimd_fp16_pending_def, asl_fpsimd_bf16_pending_def,
   asl_fpsimd_scalar_pending_def, asl_fpsimd_three_extra_pending_def,
   asl_fpsimd_element_fp_pending_def, asl_fpsimd_immediate_fp_pending_def]

fun reject_encoded_pending (asms,g) =
  let val predicate = rator (dest_neg g)
      val (_,proof) = List.find (same_const predicate o fst) encoded_pending_proofs |> valOf
  in proof (asms,g) end

val reject_pending_mask =
  rpt (pop_assum mp_tac) >>
  simp_tac bool_ss
    [pair_ok_def, writeback_ok_def, writes_back_def, three_same_ok_def,
     two_misc_ok_def, across_ok_def, by_element_ok_def, simd_shift_imm_ok_def,
     three_different_ok_def, three_extension_ok_def, simd_copy_ok_def, LET_THM, listTheory.MEM] >>
  word_numeral_guards >>
  encoded_word_blast

Triviality encoded_outside_pending:
  encode i = SOME w ⇒ ¬asl_pending w
Proof
  Cases_on `i` >>
  rpt split_encoding_fields >>
  simp_tac bool_ss
    ([encode_def, single_encoding_def, pair_mode_bits_def, optionTheory.SOME_11,
      optionTheory.NOT_SOME_NONE, optionTheory.NOT_NONE_SOME, COND_EXPAND,
      simd_transfer_base_def, fp_unary_base_def, fp_binary_base_def,
      bit_op_base_def, cssc_unary_base_def, aes_base_def,
      arm64IsaTheory.index_mode_distinct, arm64IsaTheory.index_mode_case_def]) >>
  rw[] >>
  simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    [asl_pending_def, reg_fields_def, insert_field_def, flag_field_def,
                    mem_base_def, pair_encoding_def] >>
  select_encoded_pending ``((27 >< 25) (w:word32) : word3) = 5w`` >>
  select_encoded_pending ``((28 >< 26) (w:word32) : word3) = 5w`` >>
  select_encoded_pending ``word_bit 27 (w:word32)`` >>
  select_encoded_pending ``word_bit 25 (w:word32)`` >>
  select_encoded_pending ``((27 >< 25) (w:word32) : word3) = 7w`` >>
  simp_tac bool_ss
    [asl_load_store_pending_def, asl_fpsimd_pending_def, asl_fpsimd_b21_pending_def,
     asl_fpsimd_rest_pending_def, DE_MORGAN_THM] >>
  rpt conj_tac >>
  (ALL_TAC >- (reject_encoded_pending >> (ALL_TAC >- reject_pending_mask)))
QED

Theorem asl_pending_unmodeled:
  ∀w. asl_pending w ⇒ decode armv9_4 w = NONE
Proof
  gen_tac >> Cases_on `decode armv9_4 w` >>
  metis_tac[encode_of_decode, encoded_outside_pending]
QED
