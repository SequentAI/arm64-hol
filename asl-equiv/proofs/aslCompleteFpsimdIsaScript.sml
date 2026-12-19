Theory aslCompleteFpsimdIsa
Ancestors arm64Isa
Libs aslCompleteLib wordsLib

open aslCompleteLib

fun mask_fact tm =
  can (wordsSyntax.dest_word_and o lhs) (if is_neg tm then dest_neg tm else tm)

val classify_fpsimd = classify_with (List.filter mask_fact) 12

val fpsimd_encoding =
  [encode_def, insert_field_def, reg_fields_def, aes_base_def,
   optionTheory.option_case_def, optionTheory.SOME_11, COND_CLAUSES] @
  flag_bits_at [28, 29, 30]

Theorem decode_fpsimd_three_same:
  w && 0x8f200400w = 0x0e200400w ∧
  three_same_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 11)) ⇒
  decode armv9_4 w = SOME (SimdThreeSame (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 11)) (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16)))
Proof
  strip_tac >> PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED

Theorem decode_fpsimd_three_different:
  w && 0x8f200c00w = 0x0e200000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  three_different_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 11)) ⇒
  decode armv9_4 w = SOME (SimdThreeDifferent (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 11)) (w2w w) (w2w (w >>> 5)) (w2w (w >>> 16)))
Proof
  strip_tac >> PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED

Theorem decode_fpsimd_two_misc:
  w && 0x8f3e0c00w = 0x0e200800w ∧
  two_misc_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 12)) ⇒
  decode armv9_4 w = SOME (SimdTwoMisc (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 12)) (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  `¬(word_bit 28 w ∧ ¬word_bit 30 w)` by
    (Cases_on `word_bit 28 w` >> Cases_on `word_bit 30 w` >> gvs[two_misc_ok_def, LET_THM]) >>
  `w && 0x50000000w ≠ 0x10000000w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED

Theorem decode_fpsimd_across:
  w && 0x8f3e0c00w = 0x0e300800w ∧
  across_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 12)) ⇒
  decode armv9_4 w = SOME (SimdAcross (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
               (w2w (w >>> 22)) (w2w (w >>> 12)) (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  `¬(word_bit 28 w ∧ ¬word_bit 30 w)` by
    (Cases_on `word_bit 28 w` >> Cases_on `word_bit 30 w` >> gvs[across_ok_def, LET_THM]) >>
  `w && 0x50000000w ≠ 0x10000000w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED

Theorem decode_fpsimd_aes:
  w && 0xfffffc00w = aes_base op ⇒
  decode armv9_4 w = SOME (Aes op (w2w w) (w2w (w >>> 5)))
Proof
  Cases_on `op` >> simp_tac bool_ss [aes_base_def] >>
  strip_tac >> PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED

Theorem decode_fpsimd_sha_two:
  w && 0xfffe0c00w = 0x5e280800w ∧ (w2w (w >>> 12) : word5) <+ 3w ⇒
  decode armv9_4 w = SOME (ShaTwo (w2w (w >>> 12)) (w2w w) (w2w (w >>> 5)))
Proof
  strip_tac >>
  `w2n (w2w (w >>> 12) : word5) < 3` by fs[wordsTheory.WORD_LO] >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_fpsimd >> classify_fpsimd >> classify_fpsimd >> classify_fpsimd >>
  classify_fpsimd >> classify_fpsimd >>
  asm_simp_tac bool_ss (fpsimd_encoding @ [Once wordsTheory.WORD_AND_COMM]) >>
  encoding_tac >> simp[]
QED
