(* Shared fetch proof for the Armv9.4-A instruction simulations. *)
Theory aslStep
Ancestors aslLemmas arm64Isa
Libs aslEvalLib dep_rewrite

(* Fetching from PC reads the instruction arm64-hol fetches. *)
Theorem asl_fetch:
  arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  bindS (CreateAccDescIFetch ()) (λacc. AArch64_MemSingle_read s.pc 4 acc T)
    (asl with memstate := asl_mem s.mem) =
  {(Value (fetch functional_storage s), asl with memstate := asl_mem s.mem)}
Proof
  strip_tac >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

(* The specification's step up to the execution of the instruction fetched,
   which is arm64-hol's. *)
Theorem asl_next_fetch:
  state_rel s asl ∧ arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  arm64_asl_next asl =
  seqS (ExecuteA64 (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)
Proof
  strip_tac >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_RHS_STEP_TAC >> aslEvalLib.EXEC_RHS_STEP_TAC >>
  aslEvalLib.EXEC_RHS_STEP_TAC >> aslEvalLib.EXEC_RHS_STEP_TAC >>
  MATCH_ACCEPT_TAC EQ_REFL
QED

Theorem asl_halted_false[local]:
  arm64_asl_ok asl ⇒ Halted () asl = {(Value F, asl)}
Proof
  strip_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  `∀(w:word32) (f:num -> bool).
    ((5 >< 0) (word_modify (λi. COND (29 ≤ i ∧ i ≤ 30) (f i)) w) : word6) =
    (5 >< 0) w` by
    (simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
     srw_tac [fcpLib.FCP_ss, wordsLib.SIZES_ss, numSimps.ARITH_ss]
       [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
        wordsTheory.w2w, wordsTheory.word_modify_def]) >>
  fs[arm64_asl_ok_def, arm64_asl_config_def, armv9_typesTheory.EDSCR_ref_def]
QED

Theorem asl_execute_decode:
  arm64_asl_ok asl ⇒
  ExecuteA64 instr asl = DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) instr asl
Proof
  strip_tac >> imp_res_tac asl_halted_false >>
  simp[armv9_p32Theory.ExecuteA64_def, sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem asl_next_decode:
  state_rel s asl ∧ arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  arm64_asl_next asl =
  seqS (DecodeA64 (w2ui s.pc) (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)
Proof
  strip_tac >> drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  simp[sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def] >>
  DEP_REWRITE_TAC[asl_execute_decode] >>
  gvs aslEvalLib.rel_simps
QED
