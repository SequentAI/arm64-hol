Theory aslCompleteFpsimdNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib wordsLib

open aslCompleteFpsimdWitnessLib

Triviality fadd_executes:
  IMAGE FST (DecodeA64_DataProcFPSIMD pc 0x0e20d400w
    (fpsimd_witness 0x0e20d400w 0w)) = {Value ()}
Proof
  eval_early >>
  simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >> simp[]
QED

Theorem asl_fpsimd_fadd_witness:
  asl_fpsimd_three_same_fp_pending 0x0e20d400w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0e20d400w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `0w:word128` >>
  simp_tac bool_ss [fadd_executes, pred_setTheory.IN_SING]
QED

Triviality fabs_executes:
  IMAGE FST (DecodeA64_DataProcFPSIMD pc 0x0ea0f800w
    (fpsimd_witness 0x0ea0f800w 0w)) = {Value ()}
Proof
  eval_early >>
  simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >> simp[]
QED

Theorem asl_fpsimd_fabs_witness:
  asl_fpsimd_two_misc_fp_pending 0x0ea0f800w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0ea0f800w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `0w:word128` >>
  simp_tac bool_ss [fabs_executes, pred_setTheory.IN_SING]
QED

Triviality faddp_executes:
  IMAGE FST (DecodeA64_DataProcFPSIMD pc 0x7e30d800w
    (fpsimd_witness 0x7e30d800w 0w)) = {Value ()}
Proof
  eval_early >>
  simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >> simp[]
QED

Theorem asl_fpsimd_faddp_witness:
  asl_fpsimd_reduce_fp_pending 0x7e30d800w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x7e30d800w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `0w:word128` >>
  simp_tac bool_ss [faddp_executes, pred_setTheory.IN_SING]
QED

Triviality fabs_half_executes:
  IMAGE FST (DecodeA64_DataProcFPSIMD pc 0x0ef8f800w
    (fpsimd_witness 0x0ef8f800w 0w)) = {Value ()}
Proof
  eval_early >>
  simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >> simp[]
QED

Theorem asl_fpsimd_fabs_half_witness:
  asl_fpsimd_fp16_pending 0x0ef8f800w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0ef8f800w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `0w:word128` >>
  simp_tac bool_ss [fabs_half_executes, pred_setTheory.IN_SING]
QED

Triviality bfcvtn_executes:
  IMAGE FST (DecodeA64_DataProcFPSIMD pc 0x0ea16800w
    (fpsimd_witness 0x0ea16800w 0w)) = {Value ()}
Proof
  eval_early >>
  simp_tac bool_ss [aslLemmasTheory.asl_features_v94_eq] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >>
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd >> simp[]
QED

Theorem asl_fpsimd_bfcvtn_witness:
  asl_fpsimd_bf16_pending 0x0ea16800w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0ea16800w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule fpsimd_witness_step >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `0w:word128` >>
  simp_tac bool_ss [bfcvtn_executes, pred_setTheory.IN_SING]
QED
