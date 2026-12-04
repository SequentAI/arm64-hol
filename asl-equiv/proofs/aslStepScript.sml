(* Shared fetch proof for the Armv9.4-A instruction simulations. *)
Theory aslStep
Ancestors aslLemmas arm64Isa
Libs aslEvalLib dep_rewrite

(* LSE2 checks that all four instruction bytes lie in one 16-byte block. *)
Triviality fetch_one_block:
  (a:word64) && 3w = 0w ⇒
  (i2w (&w2n (a + i2w 4) - &w2n (i2w 1 : word64)) : word64) >>> 4 << 4 =
  a >>> 4 << 4
Proof
  simp[integer_wordTheory.word_sub_i2w_w2n,
       EVAL ``i2w 4 : word64``, EVAL ``i2w 1 : word64``] >>
  blastLib.BBLAST_TAC
QED

(* Fetching from PC reads the instruction arm64-hol fetches. *)
Theorem asl_fetch_profiles:
  (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w ⇒
  bindS (CreateAccDescIFetch ()) (λacc. AArch64_MemSingle_read s.pc 4 acc T)
    (asl with memstate := asl_mem s.mem) =
  {(Value (fetch functional_storage s), asl with memstate := asl_mem s.mem)}
Proof
  rpt strip_tac >> imp_res_tac fetch_one_block >>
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
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

Theorem asl_fetch:
  arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  bindS (CreateAccDescIFetch ()) (λacc. AArch64_MemSingle_read s.pc 4 acc T)
    (asl with memstate := asl_mem s.mem) =
  {(Value (fetch functional_storage s), asl with memstate := asl_mem s.mem)}
Proof
  metis_tac[asl_fetch_profiles]
QED

Theorem asl_fetch_full:
  arm64_asl_full asl ∧ s.pc && 3w = 0w ⇒
  bindS (CreateAccDescIFetch ()) (λacc. AArch64_MemSingle_read s.pc 4 acc T)
    (asl with memstate := asl_mem s.mem) =
  {(Value (fetch functional_storage s), asl with memstate := asl_mem s.mem)}
Proof
  metis_tac[asl_fetch_profiles]
QED

(* The specification's step up to the execution of the instruction fetched,
   which is arm64-hol's. *)
Theorem asl_next_fetch_profiles:
  state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w ⇒
  arm64_asl_next asl =
  seqS (asl_execute (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)
Proof
  rpt strip_tac >> imp_res_tac fetch_one_block >>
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
  arm64_asl_config asl ⇒ Halted () asl = {(Value F, asl)}
Proof
  strip_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  `∀(w:word32) (f:num -> bool).
    ((5 >< 0) (word_modify (λi. COND (29 ≤ i ∧ i ≤ 30) (f i)) w) : word6) =
    (5 >< 0) w` by
    (simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
     srw_tac [fcpLib.FCP_ss, wordsLib.SIZES_ss, numSimps.ARITH_ss]
       [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
        wordsTheory.w2w, wordsTheory.word_modify_def]) >>
  fs[arm64_asl_config_def, armv9_typesTheory.EDSCR_ref_def]
QED

Theorem asl_execute_decode_config:
  arm64_asl_config asl ⇒
  ExecuteA64 instr asl = DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) instr asl
Proof
  strip_tac >> imp_res_tac asl_halted_false >>
  simp[armv9_p32Theory.ExecuteA64_def, sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem asl_execute_decode:
  arm64_asl_ok asl ⇒
  ExecuteA64 instr asl = DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) instr asl
Proof
  metis_tac[asl_execute_decode_config, arm64_asl_ok_def]
QED

Triviality try_catch_rethrow:
  (∀exn x. (Ex (Throw exn), x) ∈ m a ⇒ handler exn x = throwS exn x) ⇒
  try_catchS m handler a = m a
Proof
  strip_tac >>
  `∀p. p ∈ m a ⇒
      (case p of
         (Value v, z) => returnS v z
       | (Ex (Throw exn), z) => handler exn z
       | (Ex (Failure msg), z) => {(Ex (Failure msg), z)}) = {p}` by
    (rpt strip_tac >> PairCases_on `p` >> Cases_on `p0` >>
     simp[sail2_state_monadTheory.returnS_def] >>
     Cases_on `e` >> simp[] >>
     rename1 `(Ex (Throw thrown), z) ∈ m a` >>
     qpat_x_assum `∀exn x. _ ∈ m a ⇒ _`
       (qspecl_then [`thrown`, `z`] mp_tac) >>
     simp[sail2_state_monadTheory.throwS_def]) >>
  rewrite_tac [sail2_state_monadTheory.try_catchS_def] >>
  qmatch_goalsub_abbrev_tac `IMAGE f (m a)` >>
  `IMAGE f (m a) = IMAGE (λp. {p}) (m a)` by
    (irule pred_setTheory.IMAGE_CONG >> simp[Abbr`f`] >>
     rpt strip_tac >> Cases_on `x` >> Cases_on `q` >> fs[]) >>
  pop_assum SUBST1_TAC >>
  once_rewrite_tac [pred_setTheory.EXTENSION] >>
  simp[pred_setTheory.IN_BIGUNION_IMAGE]
QED

Triviality seq_try_catch_success:
  seqS m k a = {(Value (), t)} ⇒ seqS (try_catchS m handler) k a = {(Value (), t)}
Proof
  strip_tac >>
  `try_catchS m handler a = m a` by
    (irule try_catch_rethrow >> rpt strip_tac >>
     `(Ex (Throw exn), x) ∈ seqS m k a` by
       (simp_tac (srw_ss()) [sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def,
                             pred_setTheory.IN_BIGUNION_IMAGE] >>
        qexists_tac `(Ex (Throw exn), x)` >> simp[]) >>
     qpat_x_assum `(Ex (Throw exn),x) ∈ seqS m k a` mp_tac >>
     qpat_x_assum `seqS m k a = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  fs[sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def]
QED

Theorem asl_execute_rethrow:
  (∀e z. (Ex (Throw e), z) ∈ ExecuteA64 w asl ⇒ ¬IsSEE e ∧ ¬IsExceptionTaken e) ⇒
  asl_execute w asl = ExecuteA64 w asl
Proof
  strip_tac >>
  `DecodeExecute A64 w asl = ExecuteA64 w asl` by
    (rewrite_tac[armv9_p32Theory.DecodeExecute_def, armv9_p32Theory.TryDecodeExecute_def,
                 sail2_concurrency_interfaceTheory.try_catch_def] >>
     simp_tac (srw_ss()) [] >> irule try_catch_rethrow >> rpt strip_tac >> gvs[] >> first_x_assum drule >> simp[]) >>
  rewrite_tac[asl_execute_def] >>
  irule EQ_TRANS >> qexists_tac `DecodeExecute A64 w asl` >>
  conj_tac >- (irule try_catch_rethrow >> rpt strip_tac >> gvs[] >> first_x_assum drule >> simp[]) >>
  asm_rewrite_tac[]
QED

Theorem asl_next_fetch_sim[local]:
  state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (ExecuteA64 (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  disch_then (fn hs => SUBST1_TAC (MATCH_MP asl_next_fetch_profiles hs)) >>
  strip_tac >>
  qexists_tac `next` >> asm_rewrite_tac [] >>
  rewrite_tac[asl_execute_def, armv9_p32Theory.DecodeExecute_def,
              armv9_p32Theory.TryDecodeExecute_def,
              sail2_concurrency_interfaceTheory.try_catch_def] >>
  simp_tac (srw_ss()) [] >> irule seq_try_catch_success >> irule seq_try_catch_success >>
  asm_rewrite_tac []
QED

Theorem asl_next_decode_sim[local]:
  state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (DecodeA64 (w2ui s.pc) (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  disch_then (fn hs =>
    strip_assume_tac hs >> strip_tac >>
    ho_match_mp_tac (MATCH_MP asl_next_fetch_sim hs)) >>
  qexists_tac `next` >> asm_rewrite_tac [] >>
  simp[sail2_state_monadTheory.seqS_def, sail2_state_monadTheory.bindS_def] >>
  DEP_REWRITE_TAC[asl_execute_decode_config] >>
  gvs (sail2_state_monadTheory.seqS_def :: sail2_state_monadTheory.bindS_def ::
       aslEvalLib.rel_simps)
QED

Theorem asl_next_fetch:
  state_rel s asl ∧ arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (ExecuteA64 (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  metis_tac[asl_next_fetch_sim]
QED

Theorem asl_next_fetch_full:
  state_rel s asl ∧ arm64_asl_full asl ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (ExecuteA64 (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  metis_tac[asl_next_fetch_sim]
QED

Theorem asl_next_decode:
  state_rel s asl ∧ arm64_asl_ok asl ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (DecodeA64 (w2ui s.pc) (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  metis_tac[asl_next_decode_sim]
QED

Theorem asl_next_decode_full:
  state_rel s asl ∧ arm64_asl_full asl ∧ s.pc && 3w = 0w ⇒
  (∃next. seqS (DecodeA64 (w2ui s.pc) (fetch functional_storage s))
    (bindS (read_regS BranchTaken_ref)
       (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate :=
       asl.regstate with <|
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>) = {(Value (), next)} ∧ P next) ⇒
  ∃next. arm64_asl_next asl = {(Value (), next)} ∧ P next
Proof
  metis_tac[asl_next_decode_sim]
QED
