Theory aslCompleteFpsimdLowTransfer
Ancestors aslCompleteCommon aslSimCrypto aslSimSimdExtract aslSimSimdTable aslSimSimdPermute
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib arm64IsaTheory arm64AslTheory

val decoded_sim_if = mk_decoded_sim_if ()
val reduce_transfers = reduce_fpsimd ``(w:word32) && 0x8f200400w = 0x0e000000w``
val classify_transfers = classify_with word_facts 8

Triviality extract_ok:
  simd_extract_ok (word_bit 30 w) (w2w ((w:word32) >>> 11)) ⇔
  word_bit 30 w ∨ ¬word_bit 14 w
Proof
  simp_tac bool_ss
    [simd_extract_ok_def, aslLemmasTheory.w2n_lt_word_lo, EVAL ``8 < dimword(:4)``] >>
  blastLib.BBLAST_TAC
QED

Triviality sha_opcode_bound:
  (w2n (opc:word3) < 7) ⇔ opc ≠ 7w
Proof
  wordsLib.Cases_on_word_value `opc` >> EVAL_TAC
QED

Triviality transfers_decode:
  (w && 0xffe08c00w = 0x5e000000w ∧ (w2w (w >>> 12):word3) ≠ 7w ∨
   w && 0xbfe08400w = 0x2e000000w ∧ (word_bit 30 w ∨ ¬word_bit 14 w) ∨
   w && 0xbfe08c00w = 0x0e000000w ∨
   w && 0xbf208c00w = 0x0e000800w ∧
     simd_permute_ok (word_bit 30 w) (w2w (w >>> 22)) (w2w (w >>> 12))) ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_transfers >> classify_transfers >> classify_transfers >> classify_transfers >>
  classify_transfers >> classify_transfers >> classify_transfers >> classify_transfers >>
  classify_transfers >> classify_transfers >>
  asm_simp_tac bool_ss
    ([decoded_sim_if, encode_def, reg_fields_def, insert_field_def,
      optionTheory.option_case_def, optionTheory.SOME_11, extract_ok, sha_opcode_bound] @
      flag_bits_at [12,30]) >>
  encoding_tac >>
  simp_tac bool_ss (decoded_sim_if :: map (CONJUNCT2 o REWRITE_RULE [asl_sim_both_def] o SPEC_ALL)
    [asl_sim_simd_extract, asl_sim_simd_table, asl_sim_simd_permute,
     aslSimCryptoShaTheory.asl_sim_sha_three])
QED

val use_transfer =
  CCONTR_TAC >>
  qpat_x_assum `¬∃i. decode _ _ = SOME _ ∧ _` mp_tac >>
  simp_tac bool_ss [] >>
  irule transfers_decode >>
  simp_tac bool_ss [simd_permute_ok_def] >>
  (fn (asms,g) => ACCEPT_TAC (word_implies (word_facts asms) g) (asms,g))

Theorem asl_fpsimd_low_transfer_rejects:
  w && 0x8f200400w = 0x0e000000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬(∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  reduce_transfers >> reduce_transfers >> reduce_transfers >> reduce_transfers >>
  rpt split_fpsimd >>
  close_undefined >>
  (use_transfer ORELSE split_fpsimd_bit 30) >>
  (use_transfer ORELSE split_fpsimd_bit 14) >>
  (use_transfer ORELSE split_fpsimd_bit 22) >>
  (use_transfer ORELSE split_fpsimd_bit 23) >>
  (use_transfer ORELSE reject_with_msb 14 11 ORELSE reject_with_exec)
QED
