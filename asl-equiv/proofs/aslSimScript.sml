(* The simulation of arm64-hol's step by the Armv9.4-A specification's. *)
Theory aslSim
Ancestors
  aslStep aslSimScalar aslSimAlu aslSimBitfield aslSimBitOp aslSimCompare
  aslSimCrc aslSimDivide aslSimExtend aslSimExtract aslSimImmediate aslSimLogical
  aslSimMultiply aslSimShift arm64Isa arm64IsaCv
Libs aslEvalLib

val rel_simps = aslEvalLib.rel_simps

Theorem asl_sim_add_imm:
  asl_sim (AddImm sf sub flags shift d n imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `flags` >> Cases_on `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.flag_field_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.write_arith_def :: arm64IsaTheory.arm_add_with_carry_def :: rel_simps))
QED

Theorem asl_sim_nop:
  asl_sim Nop
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  gvs[arm64IsaTheory.encode_def, arm64IsaTheory.execute_with_def] >>
  aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
  irule_at (Pos hd) EQ_REFL >>
  gvs rel_simps
QED

Theorem asl_sim_fmov_x:
  asl_sim (SimdTransfer FmovX d n)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.simd_transfer_base_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg64 >>
   gvs (arm64IsaTheory.simd_extract_def :: rel_simps))
QED

(* FMOV Dd, Xn: the specification's write of a SIMD&FP register reads the
   current vector lengths first. *)
Theorem asl_sim_fmov_to_d:
  asl_sim (SimdTransfer FmovToD d n)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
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
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.gpr_def :: listTheory.LENGTH_LUPDATE :: rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[Num_ABS_31_w2n, access_list_dec_LUPDATE, listTheory.EL_LUPDATE,
      w2w_write_low64, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS])
QED

Theorem update_cong[local]:
  a = a' ∧ b = b' ∧ m = m' ⇒ (a =+ b) m = (a' =+ b') m'
Proof
  simp[]
QED

(* A 16-byte-aligned SP plus a scaled doubleword offset is 8-byte aligned. *)
Theorem sp_offset_aligned[local]:
  15w && (sp:word64) = 0w ⇒ (2 >< 0) (sp + w2w (imm:word12) ≪ 3) ≠ 0w:word3 ⇒ F
Proof
  blastLib.BBLAST_TAC
QED

(* LDR (immediate, unsigned offset), 64-bit, at any address: the
   specification reads an unaligned doubleword byte by byte. *)
Theorem asl_sim_ldr_x:
  asl_sim (MemImm F 1w 3w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>
  Cases_on `(2 >< 0) (base_reg functional_storage s n + w2w imm ≪ 3) = (0w:word3)` >>
  (gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
   res_tac >> imp_res_tac sp_offset_aligned) >>~-
  ([`ExecuteA64 _`],
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[load_bits, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
       wordsTheory.EXTRACT_ALL_BITS, arm64IsaTheory.load_extend_def,
       arm64IsaTheory.put_loaded_def, arm64IsaTheory.finish_mem_def,
       arm64IsaTheory.writes_back_def] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   (* The unaligned read assembles the doubleword byte by byte. *)
   rw[] >>
   rewrite_tac[GSYM wordsTheory.WORD_ADD_ASSOC] >>
   qspec_tac (`s.regs n + w2w imm ≪ 3`, `a`) >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos,
        wordsTheory.WORD_ADD_COMM] >>
   blastLib.BBLAST_TAC)
QED

(* STR (immediate, unsigned offset), 64-bit, at any address. *)
Theorem asl_sim_str_x:
  asl_sim (MemImm F 0w 3w t n (Scaled imm))
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `t = 31w` >> Cases_on `n = 31w` >>
  Cases_on `(2 >< 0) (base_reg functional_storage s n + w2w imm ≪ 3) = (0w:word3)` >>
  (gvs[arm64IsaTheory.encode_def, arm64IsaTheory.mem_opc_ok_def,
       arm64IsaTheory.single_encoding_def, arm64IsaTheory.mem_base_def,
       arm64IsaTheory.flag_field_def, arm64IsaTheory.reg_fields_def,
       arm64IsaTheory.insert_field_def, arm64IsaTheory.execute_with_def,
       arm64IsaTheory.execute_mem_def, arm64IsaTheory.base_reg_def,
       arm64IsaTheory.functional_storage_def, arm64IsaTheory.transfer_scale_def,
       arm64IsaTheory.is_prefetch_def, arm64IsaTheory.mem_load_def,
       arm64IsaTheory.check_sp_def, arm64IsaTheory.indexed_addr_def,
       arm64IsaTheory.stored_value_def, arm64IsaTheory.gpr_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   qpat_x_assum `_ = Next _` (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
   res_tac >> imp_res_tac sp_offset_aligned) >>~-
  ([`ExecuteA64 _`],
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs[arm64IsaTheory.finish_mem_def, arm64IsaTheory.writes_back_def,
       write_bytes_fields] >>
   reverse conj_tac >- gvs rel_simps >>
   gvs rel_simps >>
   simp[listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq,
        write_bytes_fields] >>
   (* The bytes the specification stores, as arm64-hol writes them. *)
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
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

Theorem asl_pilot_sim:
  asl_pilot i ⇒ asl_sim i
Proof
  rw[asl_pilot_def] >>
  simp[asl_sim_nop, asl_sim_add_imm, asl_sim_fmov_x, asl_sim_fmov_to_d, asl_sim_ldr_x,
       asl_sim_str_x]
QED

Theorem asl_step_pilot:
  step feat s = Next s' ∧ decode feat (fetch functional_storage s) = SOME i ∧
  asl_pilot i ∧ state_rel s asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel s' asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_sim, asl_pilot_sim]
QED

(* The same for arm64-hol's executable step, through step_cv_refines. *)
Theorem asl_step_cv_pilot:
  step_cv feat c = Next c' ∧
  decode feat (fetch functional_storage (abstract_state c)) = SOME i ∧
  asl_pilot i ∧ state_rel (abstract_state c) asl ∧ arm64_asl_ok asl ⇒
  ∃asl'. arm64_asl_next asl = {(Value (), asl')} ∧
         state_rel (abstract_state c') asl' ∧ arm64_asl_ok asl'
Proof
  metis_tac[asl_step_cv_sim, asl_pilot_sim]
QED

(* Scalar instruction simulation, including the pilot memory cases. *)
Definition asl_scalar_def:
  asl_scalar i ⇔ asl_pilot i ∨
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
    | SimdTransfer opn _ _ => (opn = FmovW ∨ opn = FmovX ∨ opn = FmovToD)
    | _ => F
End

Theorem asl_scalar_sim:
  asl_scalar i ⇒ asl_sim i
Proof
  Cases_on `i` >>
  simp[asl_scalar_def, asl_pilot_sim, asl_pilot_def,
       asl_sim_scalar_cases, asl_sim_alu_cases, asl_sim_compare_cases,
       asl_sim_multiply_cases, asl_sim_variable_shift, asl_sim_extract,
       asl_sim_divide, asl_sim_bit_op, asl_sim_logical_reg, asl_sim_logical_imm,
       asl_sim_bitfield, asl_sim_add_extend, asl_sim_crc32, asl_sim_fmov_to_d,
       asl_sim_nop, asl_sim_add_imm, asl_sim_fmov_x, asl_sim_ldr_x, asl_sim_str_x] >>
  rpt strip_tac >> gvs[asl_sim_scalar_cases, asl_sim_fmov_x, asl_sim_fmov_to_d,
                        asl_sim_ldr_x, asl_sim_str_x]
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
