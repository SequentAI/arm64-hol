Theory aslCompleteLoadStoreDecode
Ancestors arm64Asl
Libs aslCompleteLib wordsLib

open aslCompleteLib

Theorem asl_dispatch_load_store:
  word_bit 27 w ∧ ¬word_bit 25 w ⇒
  DecodeA64 pc w = DecodeA64_LoadStore pc w
Proof
  strip_tac >>
  `((28 >< 25) w : word4) ≠ 0w ∧ ((28 >< 25) w : word4) ≠ 1w ∧
   ((28 >< 25) w : word4) ≠ 2w ∧ ((28 >< 25) w : word4) ≠ 3w ∧
   ((28 >< 26) w : word3) ≠ 4w ∧ ((28 >< 26) w : word3) ≠ 5w ∧
   ((27 >< 27) w : word1) = 1w ∧ ((25 >< 25) w : word1) = 0w` by
    (pop_assum mp_tac >> pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  simp[armv9_p32Theory.DecodeA64_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]
QED

Theorem asl_decode_clause_nested:
  bindS
    (and_boolM (returnS matches)
       (and_boolM (returnS extra)
          (bindS (read_regS SEE_ref) (λseen. returnS (seen < see)))))
    (λselected. if selected then bindS (write_regS SEE_ref see) body else rest) a =
  if matches ∧ extra ∧ SEE_ref.read_from a.regstate < see then
    body () (a with regstate := SEE_ref.write_to see a.regstate)
  else rest a
Proof
  Cases_on `matches` >> Cases_on `extra` >>
  Cases_on `SEE_ref.read_from a.regstate < see` >>
  simp[sail2_monadic_combinatorsTheory.and_boolM_def,
       sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.updateS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

fun memory_mask tm =
  is_eq tm andalso (wordsSyntax.is_word_and (lhs tm) orelse
                    wordsSyntax.is_word_and (rhs tm))

val classify_memory = classify_with (List.filter memory_mask) 8

val memory_encoding =
  [encode_def, mem_base_def, reg_fields_def, insert_field_def,
   single_encoding_def, pair_encoding_def] @ flag_bits_at [12, 21, 22, 23, 26, 30]

Theorem decode_load_store_literal:
  w && 0x3b000000w = 0x18000000w ∧
  (¬word_bit 26 w ∨ (w2w (w >>> 30) : word2) ≠ 3w) ⇒
  decode armv9_4 w =
    SOME (LoadLiteral (word_bit 26 w) (w2w (w >>> 30))
            (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  asm_simp_tac bool_ss
    ([optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @ memory_encoding) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_scaled:
  w && 0x3b000000w = 0x39000000w ∧
  mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇒
  decode armv9_4 w =
    SOME (MemImm (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
            (w2w w) (w2w (w >>> 5)) (Scaled (w2w (w >>> 10))))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  asm_simp_tac bool_ss
    ([optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @ memory_encoding) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_register:
  w && 0x3b200c00w = 0x38200800w ∧
  mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
  word_bit 1 (w2w (w >>> 13) : word3) ⇒
  decode armv9_4 w =
    SOME (MemReg (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
            (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16))
            (w2w (w >>> 13)) (word_bit 12 w))
Proof
  strip_tac >>
  `0x3b200c00w && w = 0x38200800w` by
    (ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  asm_simp_tac bool_ss
    ([optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @ memory_encoding) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_unscaled:
  w && 0x3b200000w = 0x38000000w ∧
  mode = (if word_bit 11 w then if word_bit 10 w then PreIndex else Unprivileged
          else if word_bit 10 w then PostIndex else Offset) ∧
  mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
  (word_bit 26 w ⇒ mode ≠ Unprivileged) ∧
  (is_prefetch (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇒ mode = Offset) ∧
  (¬word_bit 26 w ⇒ writeback_ok mode (w2w (w >>> 5)) (w2w w)) ⇒
  decode armv9_4 w =
    SOME (MemImm (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30))
            (w2w w) (w2w (w >>> 5)) (Unscaled mode (w2w (w >>> 12))))
Proof
  strip_tac >>
  qpat_x_assum `mode = _` SUBST_ALL_TAC >>
  `0x3b200000w && w = 0x38000000w` by
    (ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  Cases_on `word_bit 11 w` >> Cases_on `word_bit 10 w` >> Cases_on `word_bit 26 w` >>
  fs (memory_encoding @ [optionTheory.SOME_11, flag_field_def]) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_pair:
  w && 0x3a000000w = 0x28000000w ∧
  mode = (if word_bit 24 w then if word_bit 23 w then PreIndex else Offset
          else if word_bit 23 w then PostIndex else NonTemporal) ∧
  pair_ok (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w) mode
    (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5)) ⇒
  decode armv9_4 w =
    SOME (MemPair (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w) mode
            (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5)) (w2w (w >>> 15)))
Proof
  strip_tac >>
  qpat_x_assum `mode = _` SUBST_ALL_TAC >>
  `0x3a000000w && w = 0x28000000w` by
    (ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  Cases_on `word_bit 24 w` >> Cases_on `word_bit 23 w` >>
  fs (memory_encoding @ [pair_mode_bits_def, optionTheory.SOME_11]) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_multi:
  w && 0xbf200000w = 0x0c000000w ∧
  multi_ok (word_bit 30 w) (w2w (w >>> 12)) (w2w (w >>> 10)) ∧
  (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w) ⇒
  decode armv9_4 w =
    SOME (MemMulti (word_bit 30 w) (word_bit 22 w) (word_bit 23 w)
            (w2w (w >>> 16)) (w2w (w >>> 12)) (w2w (w >>> 10))
            (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  asm_simp_tac bool_ss
    ([optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @ memory_encoding) >>
  encoding_tac >> simp[]
QED

Theorem decode_load_store_lane:
  w && 0xbf000000w = 0x0d000000w ∧
  lane_ok (word_bit 22 w) (w2w (w >>> 13)) (word_bit 12 w) (w2w (w >>> 10)) ∧
  (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w) ⇒
  decode armv9_4 w =
    SOME (MemLane (word_bit 30 w) (word_bit 22 w) (word_bit 23 w)
            (w2w (w >>> 16)) (word_bit 21 w) (w2w (w >>> 13))
            (word_bit 12 w) (w2w (w >>> 10)) (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, classification] >>
  classify_memory >> classify_memory >> classify_memory >>
  classify_memory >> classify_memory >> classify_memory >>
  asm_simp_tac bool_ss
    ([optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @ memory_encoding) >>
  encoding_tac >> simp[]
QED
