Theory aslCompleteFpsimdHighCrypto
Ancestors aslCompleteCommon aslSimCrypto arm64Isa
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib

val decoded_sim_if = mk_decoded_sim_if ()

val reduce_crypto = reduce_fpsimd ``(w:word32) && 0x80000000w = 0x80000000w``

val encodings =
  [encode_def, reg_fields_def, insert_field_def, LET_THM, optionTheory.option_case_def,
   optionTheory.SOME_11] @ flag_bits_at [14]
fun crypto_facts asms =
  List.filter (fn tm =>
    is_eq tm orelse is_conj tm) (word_facts asms)

val classify_crypto = classify_with crypto_facts 2

Triviality crypto_simulates:
  asl_crypto_instr i ⇒ asl_sim_full i
Proof
  metis_tac[asl_crypto_sim_both, arm64AslTheory.asl_sim_both_def]
QED

fun select_guard (asms,g) =
  let
    val known = List.filter (fn tm => is_eq tm orelse is_conj tm orelse
      can (wordsSyntax.dest_word_and o lhs o dest_neg) tm) asms
    val th = word_implies known g
  in ACCEPT_TAC th (asms,g) end

Triviality crypto_decodes:
  (w && 0xff808000w = 0xce000000w ∧ w && 0x00600000w ≠ 0x00600000w ∨
   w && 0xffe0c000w = 0xce408000w ∨
   w && 0xffe0b000w = 0xce608000w ∧ w && 0x00004c00w ≠ 0x00004c00w ∨
   w && 0xffe00000w = 0xce800000w ∨
   w && 0xfffff800w = 0xcec08000w) ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  classify_crypto >> classify_crypto >> classify_crypto >> classify_crypto >>
  simp_tac bool_ss (decoded_sim_if :: encodings) >>
  rpt conj_tac >>
  TRY (irule crypto_simulates >> simp[asl_crypto_instr_def]) >>
  simp_tac bool_ss
    [COND_RAND, COND_RATOR, COND_EXPAND, optionTheory.SOME_11, optionTheory.NOT_SOME_NONE] >>
  rpt conj_tac >>
  simp_tac bool_ss
    [aslLemmasTheory.w2n_lt_word_lo, EVAL ``2 < dimword(:2)``] >>
  rpt (pop_assum mp_tac) >> blastLib.BBLAST_TAC
QED

Theorem asl_fpsimd_high_crypto_rejects:
  w && 0x80000000w = 0x80000000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬(∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  rpt split_fpsimd >>
  close_undefined >>
  CCONTR_TAC >>
  qpat_x_assum `¬∃i. decode _ _ = SOME _ ∧ _` mp_tac >>
  simp_tac bool_ss [] >>
  irule crypto_decodes >>
  select_guard
QED
