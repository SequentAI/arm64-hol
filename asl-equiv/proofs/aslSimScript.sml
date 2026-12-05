(* The forward simulation. The opt-in ASL build also checks reverse
   completeness through the aslComplete ancestor. *)
Theory aslSim
Ancestors
  aslComplete aslStep aslSimMem aslSimScalar aslSimAlu aslSimBitfield aslSimBitOp aslSimCompare
  aslSimCrc aslSimCssc aslSimDivide aslSimExtend aslSimExtract aslSimImmediate aslSimLogical
  aslSimMultiply aslSimShift aslSimCrypto aslSimSimdData aslSimSimdThreeExtension
  aslSimSimdByElement arm64Isa arm64IsaCv
Libs aslEvalLib

val rel_simps = aslEvalLib.rel_simps

Theorem asl_sim_add_imm = aslEvalLib.pilot_simulation asl_sim_add_imm_both

Theorem asl_sim_nop = aslEvalLib.pilot_simulation asl_sim_nop_both

Theorem asl_sim_fmov_x_both:
  asl_sim_both (SimdTransfer FmovX d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg64 >>
   gvs (arm64IsaTheory.simd_extract_def :: rel_simps))
QED

Theorem asl_sim_fmov_x = aslEvalLib.pilot_simulation asl_sim_fmov_x_both

(* FMOV Dd, Xn: the specification's write of a SIMD&FP register reads the
   current vector lengths first. *)
Theorem asl_sim_fmov_to_d_both:
  asl_sim_both (SimdTransfer FmovToD d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   (* The specification leaves open whether the bits above 64 are zeroed up
      to the maximum vector length or only up to the current one. *)
   Cases_on `ARB:bool` >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.gpr_def :: listTheory.LENGTH_LUPDATE :: rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE, listTheory.EL_LUPDATE,
      w2w_write_low64, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS])
QED

Theorem asl_sim_fmov_to_d = aslEvalLib.pilot_simulation asl_sim_fmov_to_d_both

(* LDR (immediate, unsigned offset), 64-bit, at any address. *)
Theorem asl_sim_ldr_x:
  asl_sim (MemImm F 1w 3w t n (Scaled imm))
Proof
  MATCH_ACCEPT_TAC
    (aslEvalLib.pilot_simulation aslSimMemImmScaledTheory.asl_sim_imm_scaled_load)
QED

(* STR (immediate, unsigned offset), 64-bit, at any address. *)
Theorem asl_sim_str_x:
  asl_sim (MemImm F 0w 3w t n (Scaled imm))
Proof
  MATCH_ACCEPT_TAC
    (aslEvalLib.pilot_simulation aslSimMemImmScaledTheory.asl_sim_imm_scaled_store)
QED

(* An arm64-hol step of an instruction the specification simulates is
   simulated by the specification's step. *)
Theorem asl_step_sim:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_sim i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  rw[arm64IsaTheory.step_def, arm64IsaTheory.step_with_def] >>
  gvs[asl_sim_def] >> imp_res_tac arm64IsaTheory.encode_of_decode >>
  metis_tac[]
QED

Theorem asl_step_cv_sim:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_sim i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  strip_tac >> irule asl_step_sim >>
  simp[] >> qexistsl_tac [`feat`, `i`, `abstract_state c`] >>
  simp[step_cv_refines, abstract_result_def]
QED

(* The instructions of the pilot. *)
Definition asl_pilot_def:
  asl_pilot i ⇔
    i = Nop ∨ (∃sf sub flags shift d n imm. i = AddImm sf sub flags shift d n imm) ∨
    (∃d n. i = SimdTransfer FmovX d n) ∨ (∃d n. i = SimdTransfer FmovToD d n) ∨
    (∃t n imm. i = MemImm F 1w 3w t n (Scaled imm)) ∨
    (∃t n imm. i = MemImm F 0w 3w t n (Scaled imm))
End

Triviality asl_pilot_sim_both:
  asl_pilot i ⇒ asl_sim_both i
Proof
  rw[asl_pilot_def] >>
  simp[asl_sim_nop_both, asl_sim_add_imm_both, asl_sim_fmov_x_both, asl_sim_fmov_to_d_both] >>
  irule asl_mem_sim_both >> simp[asl_mem_instr_def]
QED

Theorem asl_pilot_sim:
  asl_pilot i ⇒ asl_sim i
Proof
  metis_tac[asl_pilot_sim_both, asl_sim_both_def]
QED

Theorem asl_step_pilot:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_pilot i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, asl_pilot_sim]
QED

(* An arm64-hol step of a general-register or SIMD&FP load or store is
   simulated by the specification's step. *)
Theorem asl_step_mem:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_mem_instr i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, aslSimMemTheory.asl_mem_sim]
QED

(* The same for arm64-hol's executable step, through step_cv_refines. *)
Theorem asl_step_cv_pilot:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_pilot i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  strip_tac >> irule asl_step_pilot >>
  simp[] >> qexistsl_tac [`feat`, `i`, `abstract_state c`] >>
  simp[arm64IsaCvTheory.step_cv_refines, arm64IsaCvTheory.abstract_result_def]
QED

(* The same for those loads and stores. *)
Theorem asl_step_cv_mem:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_mem_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  strip_tac >> irule asl_step_mem >>
  simp[] >> qexistsl_tac [`feat`, `i`, `abstract_state c`] >>
  simp[arm64IsaCvTheory.step_cv_refines, arm64IsaCvTheory.abstract_result_def]
QED

(* Scalar instruction simulation, including the verified memory cases. *)
Definition asl_scalar_def:
  asl_scalar i ⇔ asl_mem_instr i ∨ asl_pilot i ∨
    case i of
      BranchImm _ _ => T
    | BCond _ _ => T
    | CompareBranch _ _ _ _ => T
    | TestBranch _ _ _ _ => T
    | Br _ => T
    | Blr _ => T
    | Ret _ => T
    | PcAddress _ _ _ => T
    | MoveWide _ _ _ _ _ => T
    | AddShift _ _ _ _ _ _ _ _ => T
    | AddExtend _ _ _ _ _ _ _ _ => T
    | AddCarry _ _ _ _ _ _ => T
    | CondCompare _ _ _ _ _ _ _ => T
    | LogicalReg _ _ _ _ _ _ _ _ => T
    | LogicalImm _ _ _ _ _ _ _ => T
    | VariableShift _ _ _ _ _ => T
    | Bitfield _ _ _ _ _ _ => T
    | Extract _ _ _ _ _ => T
    | Select _ _ _ _ _ _ => T
    | MulAdd _ _ _ _ _ _ => T
    | MulLong _ _ _ _ _ _ => T
    | MulHigh _ _ _ _ => T
    | Divide _ _ _ _ _ => T
    | BitOp _ _ _ _ => T
    | Crc32 _ _ _ _ _ => T
    | CsscUnary _ _ _ _ => T
    | CsscMinMaxImm _ _ _ _ _ => T
    | CsscMinMaxReg _ _ _ _ _ => T
    | SimdTransfer opn _ _ => (opn = FmovW ∨ opn = FmovX ∨ opn = FmovToD)
    | _ => F
End

Theorem asl_scalar_sim_both:
  asl_scalar i ⇒ asl_sim_both i
Proof
  rw[asl_scalar_def]
  >- metis_tac[asl_mem_sim_both]
  >- metis_tac[asl_pilot_sim_both] >>
  Cases_on `i` >> gvs[
    asl_sim_scalar_cases_both, asl_sim_alu_cases_both, asl_sim_compare_cases_both,
    asl_sim_multiply_cases_both, asl_sim_variable_shift_both, asl_sim_extract_both,
    asl_sim_divide_both, asl_sim_bit_op_both, asl_sim_logical_reg_both,
    asl_sim_logical_imm_both, asl_sim_bitfield_both, asl_sim_add_extend_both,
    asl_sim_crc32_both, asl_sim_cssc_unary, asl_sim_cssc_min_max_imm,
    asl_sim_cssc_min_max_reg] >>
  rpt strip_tac >> gvs[asl_sim_scalar_cases_both, asl_sim_fmov_x_both, asl_sim_fmov_to_d_both]
QED

Theorem asl_scalar_sim:
  asl_scalar i ⇒ asl_sim i
Proof
  metis_tac[asl_scalar_sim_both, asl_sim_both_def]
QED

Theorem asl_scalar_sim_full:
  asl_scalar i ⇒ asl_sim_full i
Proof
  metis_tac[asl_scalar_sim_both, asl_sim_both_def]
QED

Theorem asl_complete_word_scalar:
  decode armv9_4 w = SOME i ∧ asl_scalar i ⇒ asl_complete_word w
Proof
  metis_tac[asl_scalar_sim_full, asl_complete_word_of_sim]
QED

Theorem asl_step_scalar:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_scalar i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, asl_scalar_sim]
QED

Theorem asl_step_cv_scalar:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_scalar i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_cv_sim, asl_scalar_sim]
QED

Triviality asl_step_full_sim:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_sim_full i ∧ state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  rw[arm64IsaTheory.step_def, arm64IsaTheory.step_with_def, asl_sim_full_def] >>
  gvs[] >> imp_res_tac arm64IsaTheory.encode_of_decode >>
  metis_tac[wordsTheory.WORD_AND_COMM]
QED

Triviality asl_step_cv_full_sim:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_sim_full i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  strip_tac >> irule asl_step_full_sim >>
  simp[] >> qexistsl_tac [`feat`, `i`, `abstract_state c`] >>
  simp[step_cv_refines, abstract_result_def]
QED

Theorem asl_step_scalar_full:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_scalar i ∧ state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_full_sim, asl_scalar_sim_full]
QED

Theorem asl_step_cv_scalar_full:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_scalar i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_cv_full_sim, asl_scalar_sim_full]
QED

Theorem asl_step_crypto:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_crypto_instr i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, asl_crypto_sim_both, asl_sim_both_def]
QED

Theorem asl_step_cv_crypto:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_crypto_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_cv_sim, asl_crypto_sim_both, asl_sim_both_def]
QED

Theorem asl_step_crypto_full:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_crypto_instr i ∧ state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_full_sim, asl_crypto_sim_both, asl_sim_both_def]
QED

Theorem asl_step_cv_crypto_full:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_crypto_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_cv_full_sim, asl_crypto_sim_both, asl_sim_both_def]
QED

Theorem asl_complete_word_crypto:
  decode armv9_4 w = SOME i ∧ asl_crypto_instr i ⇒ asl_complete_word w
Proof
  strip_tac >> drule asl_crypto_sim_both >>
  rewrite_tac[asl_sim_both_def] >> strip_tac >>
  irule asl_complete_word_of_sim >> qexists_tac `i` >> asm_rewrite_tac []
QED

Theorem asl_step_simd_data:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_simd_data_instr i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, asl_simd_data_sim_both, asl_sim_both_def]
QED

Theorem asl_step_cv_simd_data:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_simd_data_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_cv_sim, asl_simd_data_sim_both, asl_sim_both_def]
QED

Theorem asl_step_simd_data_full:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_simd_data_instr i ∧ state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_full_sim, asl_simd_data_sim_both, asl_sim_both_def]
QED

Theorem asl_step_cv_simd_data_full:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_simd_data_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_cv_full_sim, asl_simd_data_sim_both, asl_sim_both_def]
QED

Theorem asl_complete_word_simd_data:
  decode armv9_4 w = SOME i ∧ asl_simd_data_instr i ⇒ asl_complete_word w
Proof
  strip_tac >> drule asl_simd_data_sim_both >>
  rewrite_tac[asl_sim_both_def] >> strip_tac >>
  irule asl_complete_word_of_sim >> qexists_tac `i` >> asm_rewrite_tac []
QED

Definition asl_simd_ext_instr_def:
  asl_simd_ext_instr i ⇔
    ∃scalar q u size opc d n m. i = SimdThreeExtension scalar q u size opc d n m
End

Theorem asl_simd_ext_sim_full:
  asl_simd_ext_instr i ⇒ asl_sim_full i
Proof
  rw[asl_simd_ext_instr_def] >> irule asl_sim_simd_three_extension
QED

Theorem asl_step_simd_ext_full:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_simd_ext_instr i ∧ state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_full_sim, asl_simd_ext_sim_full]
QED

Theorem asl_step_cv_simd_ext_full:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_simd_ext_instr i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_cv_full_sim, asl_simd_ext_sim_full]
QED

Theorem asl_complete_word_simd_ext:
  decode armv9_4 w = SOME i ∧ asl_simd_ext_instr i ⇒ asl_complete_word w
Proof
  metis_tac[asl_complete_word_of_sim, asl_simd_ext_sim_full]
QED

Theorem asl_sim_all_full:
  ∀i. asl_sim_full i
Proof
  gen_tac >>
  `asl_scalar i ∨ asl_crypto_instr i ∨ asl_simd_data_instr i ∨
   asl_simd_ext_instr i ∨ asl_sim_full i` by
    (Cases_on `i` >>
     simp[asl_scalar_def, asl_mem_instr_def, asl_pilot_def, asl_crypto_instr_def,
          asl_simd_data_instr_def, asl_simd_ext_instr_def, asl_sim_simd_by_element] >>
     rename1 `SimdTransfer transf _ _` >> Cases_on `transf` >> simp[]) >>
  metis_tac[asl_scalar_sim_full, asl_crypto_sim_both, asl_simd_data_sim_both,
            asl_simd_ext_sim_full, asl_sim_both_def]
QED

Theorem asl_step_full:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  state_rel s asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_full_sim, asl_sim_all_full]
QED

Theorem asl_step_cv_full:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  state_rel (abstract_state c) asl ∧ arm64_asl_full asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_full asl'
Proof
  metis_tac[asl_step_cv_full_sim, asl_sim_all_full]
QED

Theorem asl_complete_word_decoded:
  ∀w i. decode armv9_4 w = SOME i ⇒ asl_complete_word w
Proof
  metis_tac[asl_complete_word_of_sim, asl_sim_all_full]
QED
