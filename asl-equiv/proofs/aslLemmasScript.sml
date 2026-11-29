(* Word-level equations for the specification's integer and bit-list
   arithmetic, used in place of their definitions in evaluation. *)
Theory aslLemmas
Ancestors arm64Asl arm64Isa arm64Simd integer_word bitstring bit list arithmetic intreal real
Libs wordsLib intLib

Theorem bools_of_nat_aux_genlist:
  ∀k x acc.
    bools_of_nat_aux (&k) x acc = GENLIST (λi. BIT (k - 1 - i) x) k ++ acc
Proof
  Induct >> simp[Once sail2_valuesAuxiliaryTheory.bools_of_nat_aux_rw] >>
  rpt gen_tac >>
  `¬(&SUC k ≤ 0 : int) ∧ &SUC k - 1 = &k : int` by intLib.ARITH_TAC >>
  simp[GENLIST, SNOC_APPEND, GENLIST_FUN_EQ, BIT_DEF] >> rw[] >>
  `k - i = SUC (k - (i + 1))` by decide_tac >>
  simp[EXP, DIV_DIV_DIV_MULT]
QED

Theorem bools_of_nat_w2v:
  bools_of_nat (&dimindex(:α)) x = w2v (n2w x : α word)
Proof
  simp[sail2_valuesTheory.bools_of_nat_def, bools_of_nat_aux_genlist, w2v_def,
       GENLIST_FUN_EQ, wordsTheory.word_index]
QED

Theorem integer_subrange_nat:
  integer_subrange (&n) (&dimindex(:α) - 1) 0 : α word = n2w n
Proof
  `&dimindex(:α) - 1 - 0 + 1 = &dimindex(:α) : int ∧
   0 + &dimindex(:α) - 1 = &dimindex(:α) - 1 : int ∧
   &dimindex(:α) - 1 + 1 = &dimindex(:α) : int ∧
   &dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int`
    by intLib.ARITH_TAC >>
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.bools_of_int_def, sail2_valuesTheory.subrange_list_def,
       sail2_valuesTheory.subrange_list_dec_def, sail2_valuesTheory.subrange_list_inc_def,
       bools_of_nat_w2v, length_w2v, v2w_w2v, integerTheory.int_ge,
       sail2_valuesTheory.nat_of_int_def] >>
  simp[TAKE_LENGTH_TOO_LONG, length_w2v, v2w_w2v]
QED

Theorem add_with_carry_overflow:
  ∀x y b. SND (SND (add_with_carry (x:α word, y, b))) ⇔
  w2i (FST (add_with_carry (x, y, b))) ≠ w2i x + w2i y + (if b then 1 else 0)
Proof
  rpt gen_tac >>
  qspec_then `x` (qx_choose_then `a` strip_assume_tac) wordsTheory.ranged_word_nchotomy >>
  qspec_then `y` (qx_choose_then `c` strip_assume_tac) wordsTheory.ranged_word_nchotomy >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `dimword(:α) = 2 * INT_MIN(:α) ∧ 0 < INT_MIN(:α)`
    by simp[wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  qabbrev_tac `u = a + c + if b then 1 else 0` >>
  `u MOD dimword(:α) = if u < dimword(:α) then u else u - dimword(:α)`
    by (rw[LESS_MOD] >> irule MOD_UNIQUE >> qexists_tac `1` >>
        unabbrev_all_tac >> Cases_on `b` >> gs[]) >>
  simp[wordsTheory.add_with_carry_def, w2i_eq_w2n, wordsTheory.word_msb_n2w_numeric] >>
  unabbrev_all_tac >> Cases_on `b` >> gs[] >> rw[] >>
  qpat_x_assum `_ MOD _ = _` kall_tac >> intLib.ARITH_TAC
QED

Definition flags_word_def:
  flags_word (n, z, c, v) = v2w [n; z; c; v] : 4 word
End

Theorem word1_cases[local]:
  ∀w:1 word. w = 0w ∨ w = 1w
Proof
  blastLib.BBLAST_TAC
QED

Theorem word1_flag:
  ((n2w (l2n 2 (bitify [] [b])) : word1) = 1w ⇔ b) ∧
  ((v2w [b] : word1) = 1w ⇔ b)
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem condition_holds_flags:
  condition_holds cond
    ((n2w (l2n 2 (bitify [] [FST flags])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [FST (SND flags)])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [FST (SND (SND flags))])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [SND (SND (SND flags))])) : word1) = 1w) ⇔
  condition_holds cond flags
Proof
  PairCases_on `flags` >> simp[word1_flag]
QED

(* Sail indexes from the high end of a bit list. Keep in-range reads on
   words, and retain the list's behavior on the other indices. *)
Theorem access_vec_dec_word[local]:
  access_vec_dec (w : α word) i =
    let k = nat_of_int (&dimindex(:α) - 1 - i) in
      if k < dimindex(:α) then bitU_of_bool (w ' (dimindex(:α) - 1 - k))
      else EL k (MAP bitU_of_bool (w2v w))
Proof
  simp[sail2_operators_mwordsTheory.access_vec_dec_def, sail2_valuesTheory.access_bv_dec_def,
       sail2_valuesTheory.access_list_def, sail2_valuesTheory.access_list_dec_def,
       sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       length_w2v] >>
  IF_CASES_TAC >> simp[EL_MAP, el_w2v, length_w2v]
QED

Theorem execute_test_branch_word =
  PURE_REWRITE_RULE [access_vec_dec_word]
    armv9_p31Theory.execute_aarch64_instrs_branch_conditional_test_def

Theorem vec_of_bits_msb:
  vec_of_bits [access_vec_dec (w:α word) (&dimindex(:α) - 1)] : 1 word =
  v2w [word_msb w]
Proof
  `&dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int` by intLib.ARITH_TAC >>
  `w2v w ≠ [] ∧ HD (w2v w) = w ' (dimindex(:α) - 1)`
    by simp[w2v_def, HD_GENLIST_COR, GENLIST_EQ_NIL] >>
  simp[rich_listTheory.MAP_HD, sail2_operators_mwordsTheory.vec_of_bits_def,
       sail2_operators_mwordsTheory.access_vec_dec_def,
       sail2_valuesTheory.access_bv_dec_def, sail2_valuesTheory.access_list_def,
       sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.of_bits_failwith_def, sail2_valuesTheory.maybe_failwith_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.nat_of_int_def, length_w2v, EL_MAP, el_w2v, wordsTheory.word_msb_def] >>
  Cases_on `w ' (dimindex(:α) - 1)` >>
  simp[sail2_valuesTheory.bitU_of_bool_def, sail2_valuesTheory.bool_of_bitU_def,
       sail2_valuesTheory.just_list_def]
QED

Theorem concat_flags[local]:
  concat_vec (concat_vec (concat_vec (v2w [a] : 1 word) (b : 1 word) : 2 word)
                (c : 1 word) : 3 word) (d : 1 word) : 4 word =
  v2w [a; b = 1w; c = 1w; d = 1w]
Proof
  simp[sail2_operators_mwordsTheory.concat_vec_def] >>
  Cases_on `a` >>
  qspec_then `b` strip_assume_tac word1_cases >>
  qspec_then `c` strip_assume_tac word1_cases >>
  qspec_then `d` strip_assume_tac word1_cases >>
  rw[] >> EVAL_TAC
QED

Theorem AddWithCarry_add_with_carry:
  AddWithCarry (x:α word) y (c:1 word) =
    (FST (add_with_carry (x, y, c = 1w)),
     flags_word (result_flags (add_with_carry (x, y, c = 1w))))
Proof
  qspecl_then [`x`, `y`, `c = 1w`] mp_tac add_with_carry_overflow >>
  qspec_then `c` strip_assume_tac word1_cases >> gvs[] >>
  simp[armv9_p3Theory.AddWithCarry_def, lemTheory.w2ui_def, wordsTheory.word_len_def,
       integerTheory.INT_ADD, integer_subrange_nat, vec_of_bits_msb,
       armv9_p1Theory.IsZero_def, sail2_operators_mwordsTheory.zeros_def, concat_flags,
       wordsTheory.add_with_carry_def, arm64IsaTheory.result_flags_def, flags_word_def] >>
  rw[]
QED

(* The specification reads and writes general-purpose registers through a
   choice among the 31 of them; these state that choice for an arbitrary
   register number. *)

(* Proves ∀k. k < c ⇒ P k by proving each instance with c. *)
fun bounded_forall_conv c t =
  (numLib.BOUNDED_FORALL_CONV c THENC
   TRY_CONV (RAND_CONV (bounded_forall_conv c))) t

val register_conv = SIMP_CONV bool_ss [FUN_EQ_THM] THENC EVAL

Theorem read_gpr_num[local]:
  ∀k. k < 31 ⇒
      read_gpr (&k) =
        (λs. {(Value (s.regstate.bitvector_64_reg ("R" ++ num_to_dec_string k)), s)})
Proof
  CONV_TAC (bounded_forall_conv register_conv) >> simp[]
QED

Theorem read_gpr_eq:
  read_gpr n =
    if 0 ≤ n ∧ n < 31 then
      (λs. {(Value (s.regstate.bitvector_64_reg ("R" ++ num_to_dec_string (Num n))), s)})
    else read_regS R30_ref
Proof
  IF_CASES_TAC
  >- (`∃k. n = &k ∧ k < 31` by (qexists_tac `Num n` >> intLib.ARITH_TAC) >>
      gvs[read_gpr_num]) >>
  simp[armv9_p1Theory.read_gpr_def] >>
  rpt (IF_CASES_TAC >- gvs[]) >> rw[]
QED

Theorem write_gpr_num[local]:
  ∀k. k < 31 ⇒
      write_gpr (&k) v =
        (λs. {(Value (),
               s with regstate :=
                 s.regstate with bitvector_64_reg :=
                   (λreg. if reg = "R" ++ num_to_dec_string k then v
                          else s.regstate.bitvector_64_reg reg))})
Proof
  CONV_TAC (bounded_forall_conv register_conv) >> simp[]
QED

Theorem write_gpr_eq:
  write_gpr n v =
    if 0 ≤ n ∧ n < 31 then
      (λs. {(Value (),
             s with regstate :=
               s.regstate with bitvector_64_reg :=
                 (λreg. if reg = "R" ++ num_to_dec_string (Num n) then v
                        else s.regstate.bitvector_64_reg reg))})
    else write_regS R30_ref v
Proof
  IF_CASES_TAC
  >- (`∃k. n = &k ∧ k < 31` by (qexists_tac `Num n` >> intLib.ARITH_TAC) >>
      gvs[write_gpr_num]) >>
  simp[armv9_p1Theory.write_gpr_def] >>
  rpt (IF_CASES_TAC >- gvs[]) >> rw[]
QED

(* Register numbers are words' unsigned values; these state comparisons of
   them as comparisons of words, which bit-blasting decides. *)

Theorem w2n_lt_word_lo:
  k < dimword(:α) ⇒ (w2n (w:α word) < k ⇔ w <+ n2w k)
Proof
  simp[wordsTheory.WORD_LO]
QED

Theorem word_lo_w2n:
  k < dimword(:α) ⇒ (k < w2n (w:α word) ⇔ n2w k <+ w)
Proof
  simp[wordsTheory.WORD_LO]
QED

(* Bounds checks on list indices compare differences with 0. *)
Theorem int_sub_lt_0:
  &a − &b < 0 : int ⇔ a < b
Proof
  intLib.ARITH_TAC
QED

Theorem w2n_eq_n2w:
  k < dimword(:α) ⇒ (w2n (w:α word) = k ⇔ w = n2w k)
Proof
  Cases_on `w` >> simp[]
QED

Theorem w2n_le_word_ls:
  k < dimword(:α) ⇒ (w2n (w:α word) ≤ k ⇔ w <=+ n2w k)
Proof
  simp[wordsTheory.WORD_LS]
QED

(* A lookup in the specification's memory is a bounds check. *)
Theorem FLOOKUP_asl_mem:
  FLOOKUP (asl_mem m) k =
    if k < 18446744073709551616 then SOME (MAP bitU_of_bool (w2v (m (n2w k))))
    else NONE
Proof
  simp[asl_mem_def, finite_mapTheory.FLOOKUP_FUN_FMAP]
QED

(* Alignment, which the specification computes with integer division, as
   shifts of words. *)
Theorem n2w_align[local]:
  ∀k. n2w (2 ** k * (w2n (x:α word) DIV 2 ** k)) : α word = x >>> k << k
Proof
  gen_tac >>
  `x >>> k = n2w (w2n x DIV 2 ** k)`
    by (`w2n (x >>> k) = w2n x DIV 2 ** k` by simp[wordsTheory.w2n_lsr] >>
        pop_assum (SUBST1_TAC o SYM) >> simp[]) >>
  simp[wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w]
QED

Theorem align_bits_word:
  align_bits instance_Sail2_values_Bitvector_Machine_word_mword_dict (x:α word) y =
    if y = 1 then x else if y = 2 then x >>> 1 << 1
    else if y = 4 then x >>> 2 << 2 else if y = 8 then x >>> 3 << 3
    else if y = 16 then x >>> 4 << 4
    else i2w (&w2n x / y * y)
Proof
  simp[sail2_valuesTheory.align_bits_def, sail2_valuesTheory.align_int_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       lemTheory.w2ui_def] >>
  rw[] >> simp[integer_wordTheory.i2w_pos] >>
  simp (map (fn k => SIMP_RULE (srw_ss()) [] (Q.SPEC k n2w_align))
            [`1`, `2`, `3`, `4`])
QED

(* Register numbers below 31 name general-purpose registers. *)
Theorem w2n_lt_31:
  w2n (w:word5) < 31 ⇔ w ≠ 31w
Proof
  Cases_on `w` >> fs[]
QED

Theorem word5_eq_n2w:
  k < 32 ⇒ ((w:word5) = n2w k ⇔ w2n w = k)
Proof
  Cases_on `w` >> fs[]
QED

(* Memory reads check that each byte address, w2n a + k, is in range. *)
Theorem w2n_lt_64:
  w2n (w:word64) < 18446744073709551616
Proof
  mp_tac (INST_TYPE [alpha |-> ``:64``] wordsTheory.w2n_lt) >> simp[]
QED

Theorem w2n_add_lt_64:
  0 < k ∧ k < 18446744073709551616 ⇒
  (w2n (w:word64) + k < 18446744073709551616 ⇔
   w <+ n2w (18446744073709551616 - k))
Proof
  strip_tac >> simp[wordsTheory.WORD_LO]
QED

(* Memory reads address byte k of an access as n2w (w2n a + k). *)
Theorem n2w_w2n_add:
  n2w (w2n (w:α word) + k) = w + n2w k
Proof
  simp[GSYM wordsTheory.word_add_n2w]
QED

(* Addresses are sums computed through integers; as words, bit-blasting can
   decide the guards on them (alignment, say). *)
Theorem add_vec_word:
  add_vec (l:α word) r = l + r
Proof
  rw[sail2_operators_mwordsTheory.add_vec_def, sail2_valuesTheory.int_of_mword_def,
     lemTheory.w2ui_def, integerTheory.INT_ADD, integer_wordTheory.i2w_def,
     wordsTheory.word_add_def]
QED

Theorem add_vec_int_word:
  add_vec_int (l:α word) r = l + i2w r
Proof
  rw[sail2_operators_mwordsTheory.add_vec_int_def, sail2_operatorsTheory.arith_op_bv_int_def,
     sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
     sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def, integerTheory.INT_ADD,
     integer_wordTheory.i2w_def, wordsTheory.word_add_def]
QED

(* Loops of the specification (over the bytes of an unaligned access, say)
   by their recursion equation. *)
Theorem foreachM_rw =
  fst (Defn.tprove_no_defn
    ((sail2_monadic_combinatorsTheory.foreachM_def,
      sail2_monadic_combinatorsTheory.foreachM_ind),
     WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))

(* Bits of memory are bitU_of_bool of the bits of bytes; reading them back
   gives the bits. *)
Theorem bool_of_bitU_eq:
  bool_of_bitU B0 = SOME F ∧ bool_of_bitU B1 = SOME T ∧ bool_of_bitU BU = NONE ∧
  bool_of_bitU (if b then B1 else B0) = SOME b
Proof
  simp[sail2_valuesTheory.bool_of_bitU_def] >> Cases_on `b` >> simp[]
QED

(* The feature register as a list of literals, for evaluation. *)
Theorem asl_features_eq = EVAL ``asl_features``

(* The instruction the specification fetches, as bits of memory. *)
Theorem fetch_bits:
    v2w [s.mem (s.pc + 3w) ' 7; s.mem (s.pc + 3w) ' 6; s.mem (s.pc + 3w) ' 5;
         s.mem (s.pc + 3w) ' 4; s.mem (s.pc + 3w) ' 3; s.mem (s.pc + 3w) ' 2;
         s.mem (s.pc + 3w) ' 1; s.mem (s.pc + 3w) ' 0; s.mem (s.pc + 2w) ' 7;
         s.mem (s.pc + 2w) ' 6; s.mem (s.pc + 2w) ' 5; s.mem (s.pc + 2w) ' 4;
         s.mem (s.pc + 2w) ' 3; s.mem (s.pc + 2w) ' 2; s.mem (s.pc + 2w) ' 1;
         s.mem (s.pc + 2w) ' 0; s.mem (s.pc + 1w) ' 7; s.mem (s.pc + 1w) ' 6;
         s.mem (s.pc + 1w) ' 5; s.mem (s.pc + 1w) ' 4; s.mem (s.pc + 1w) ' 3;
         s.mem (s.pc + 1w) ' 2; s.mem (s.pc + 1w) ' 1; s.mem (s.pc + 1w) ' 0;
         s.mem s.pc ' 7; s.mem s.pc ' 6; s.mem s.pc ' 5; s.mem s.pc ' 4;
         s.mem s.pc ' 3; s.mem s.pc ' 2; s.mem s.pc ' 1; s.mem s.pc ' 0] : word32 =
    fetch functional_storage s
Proof
  simp[arm64IsaTheory.fetch_def, numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def] >>
  blastLib.BBLAST_TAC
QED

(* A doubleword the specification loads from memory, as arm64-hol reads it. *)
Theorem load_bits:
    v2w [s.mem (a + 7w) ' 7; s.mem (a + 7w) ' 6; s.mem (a + 7w) ' 5;
         s.mem (a + 7w) ' 4; s.mem (a + 7w) ' 3; s.mem (a + 7w) ' 2;
         s.mem (a + 7w) ' 1; s.mem (a + 7w) ' 0; s.mem (a + 6w) ' 7;
         s.mem (a + 6w) ' 6; s.mem (a + 6w) ' 5; s.mem (a + 6w) ' 4;
         s.mem (a + 6w) ' 3; s.mem (a + 6w) ' 2; s.mem (a + 6w) ' 1;
         s.mem (a + 6w) ' 0; s.mem (a + 5w) ' 7; s.mem (a + 5w) ' 6;
         s.mem (a + 5w) ' 5; s.mem (a + 5w) ' 4; s.mem (a + 5w) ' 3;
         s.mem (a + 5w) ' 2; s.mem (a + 5w) ' 1; s.mem (a + 5w) ' 0;
         s.mem (a + 4w) ' 7; s.mem (a + 4w) ' 6; s.mem (a + 4w) ' 5;
         s.mem (a + 4w) ' 4; s.mem (a + 4w) ' 3; s.mem (a + 4w) ' 2;
         s.mem (a + 4w) ' 1; s.mem (a + 4w) ' 0; s.mem (a + 3w) ' 7;
         s.mem (a + 3w) ' 6; s.mem (a + 3w) ' 5; s.mem (a + 3w) ' 4;
         s.mem (a + 3w) ' 3; s.mem (a + 3w) ' 2; s.mem (a + 3w) ' 1;
         s.mem (a + 3w) ' 0; s.mem (a + 2w) ' 7; s.mem (a + 2w) ' 6;
         s.mem (a + 2w) ' 5; s.mem (a + 2w) ' 4; s.mem (a + 2w) ' 3;
         s.mem (a + 2w) ' 2; s.mem (a + 2w) ' 1; s.mem (a + 2w) ' 0;
         s.mem (a + 1w) ' 7; s.mem (a + 1w) ' 6; s.mem (a + 1w) ' 5;
         s.mem (a + 1w) ' 4; s.mem (a + 1w) ' 3; s.mem (a + 1w) ' 2;
         s.mem (a + 1w) ' 1; s.mem (a + 1w) ' 0; s.mem a ' 7; s.mem a ' 6; s.mem a ' 5;
         s.mem a ' 4; s.mem a ' 3; s.mem a ' 2; s.mem a ' 1; s.mem a ' 0] : word64 =
    w2w (read_bytes functional_storage 8 s a)
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def] >>
  blastLib.BBLAST_TAC
QED

(* A store changes only memory. *)
Theorem write_bytes_fields:
  ∀n a v s.
    (write_bytes ops n a v s).regs = s.regs ∧ (write_bytes ops n a v s).sp = s.sp ∧
    (write_bytes ops n a v s).pc = s.pc ∧ (write_bytes ops n a v s).nzcv = s.nzcv ∧
    (write_bytes ops n a v s).vregs = s.vregs ∧
    (write_bytes ops n a v s).perms = s.perms
Proof
  Induct >> simp[arm64IsaTheory.write_bytes_def]
QED

(* The bytes of an aligned doubleword do not wrap around the address space. *)
Theorem aligned8_w2n:
  (2 >< 0) (a:word64) = (0w:word3) ⇒
  w2n a + 1 = w2n (a + 1w) ∧ w2n a + 2 = w2n (a + 2w) ∧
  w2n a + 3 = w2n (a + 3w) ∧ w2n a + 4 = w2n (a + 4w) ∧
  w2n a + 5 = w2n (a + 5w) ∧ w2n a + 6 = w2n (a + 6w) ∧
  w2n a + 7 = w2n (a + 7w)
Proof
  strip_tac >>
  `a <=+ 0xFFFFFFFFFFFFFFF8w` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  fs[wordsTheory.WORD_LS, wordsTheory.word_add_def]
QED

Theorem bits_round[local]:
  EVERY (λb. b = B0 ∨ b = B1) l ⇒ MAP bitU_of_bool (MAP (λb. b = B1) l) = l
Proof
  Induct_on `l` >> rw[sail2_valuesTheory.bitU_of_bool_def] >> rw[]
QED

(* A stored bit, as the specification lists it. *)
Theorem bitU_cond_eq:
  ((if c then B1 else B0) = B1 ⇔ c) ∧ ((if c then B1 else B0) = B0 ⇔ ¬c)
Proof
  rw[]
QED

(* A byte the specification stores, as arm64-hol stores it. *)
Theorem asl_mem_update:
  LENGTH l = 8 ∧ EVERY (λb. b = B0 ∨ b = B1) l ⇒
  asl_mem m |+ (w2n a, l) = asl_mem ((a =+ v2w (MAP (λb. b = B1) l)) m)
Proof
  rw[finite_mapTheory.fmap_eq_flookup, finite_mapTheory.FLOOKUP_UPDATE,
     FLOOKUP_asl_mem, combinTheory.APPLY_UPDATE_THM] >>
  `w2n a < 18446744073709551616` by simp[wordsTheory.w2n_lt |> INST_TYPE [alpha |-> ``:64``] |> SIMP_RULE (srw_ss()) []] >>
  Cases_on `x < 18446744073709551616` >> simp[] >>
  Cases_on `a = n2w x` >>
  gvs[bitstringTheory.w2v_v2w, bitstringTheory.fixwidth_id_imp, bits_round, w2n_eq_n2w]
QED

(* The specification's register named for a general-purpose register
   number, as arm64-hol's register. *)
Theorem state_rel_gpr:
  state_rel s asl ⇒ n ≠ 31w ⇒
  asl.regstate.bitvector_64_reg (STRING #"R" (toString (w2n n))) = s.regs n
Proof
  rw[state_rel_def, gpr_rel_def] >>
  first_x_assum (qspec_then `w2n n` mp_tac) >> simp[w2n_lt_31]
QED

(* The specification computes 32-bit results on the low halves of 64-bit
   values, as arm64-hol's w2w does. *)
Theorem low_word32:
  (31 >< 0) (w:word64) : word32 = w2w w ∧
  w2w (¬w : word64) : word32 = ¬w2w w ∧
  w2w (w2w (x:word12) : word64) : word32 = w2w x ∧
  w2w ((w2w (x:word12) : word64) << k) : word32 = w2w x << k
Proof
  rpt conj_tac >- blastLib.BBLAST_TAC >- blastLib.BBLAST_TAC >- blastLib.BBLAST_TAC >>
  srw_tac [wordsLib.WORD_BIT_EQ_ss] [] >> eq_tac >> rw[]
QED

(* The flags the specification writes to PSTATE, as arm64-hol's. *)
Theorem flags_word_bits:
  (3 >< 3) (flags_word f) = v2w [FST f] : 1 word ∧
  (2 >< 2) (flags_word f) = v2w [FST (SND f)] : 1 word ∧
  (1 >< 1) (flags_word f) = v2w [FST (SND (SND f))] : 1 word ∧
  (0 >< 0) (flags_word f) = v2w [SND (SND (SND f))] : 1 word
Proof
  PairCases_on `f` >> Cases_on `f0` >> Cases_on `f1` >> Cases_on `f2` >> Cases_on `f3` >>
  EVAL_TAC
QED

Theorem extract_63_0_2048[local]:
  (63 >< 0) (x : 2048 word) : word64 = w2w (w2w x : word128)
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

(* The low 64 bits of the specification's Z register for a SIMD&FP register
   number, as evaluation leaves them, as arm64-hol's. *)
Theorem state_rel_vreg64:
  state_rel s asl ⇒
  (63 >< 0) (EL (Num (ABS (31 − &w2n n)))
               (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word64 =
  w2w (s.vregs n)
Proof
  rw[state_rel_def, vreg_rel_def, armv9_typesTheory.Z_ref_def] >>
  `w2n n < 32` by (Cases_on `n` >> fs[]) >>
  first_x_assum (qspec_then `w2n n` mp_tac) >>
  simp[sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_SUB, extract_63_0_2048]
QED

Theorem word1_condition_eq[local]:
  (((x:word1) = 1w) ⇔ y = 1w) ⇔ x = y
Proof
  blastLib.BBLAST_TAC
QED

Theorem word1_condition_zero[local]:
  (x:word1) = 0w ⇔ x ≠ 1w
Proof
  blastLib.BBLAST_TAC
QED

(* Conditions inspect only NZCV, including the two always-true encodings. *)
Theorem ConditionHolds_word:
  ConditionHolds cond =
    bindS (read_regS PSTATE_ref)
      (λp. returnS
        (condition_holds cond
          (p.ProcState_N = 1w, p.ProcState_Z = 1w,
           p.ProcState_C = 1w, p.ProcState_V = 1w)))
Proof
  wordsLib.Cases_on_word_value `cond` >>
  CONV_TAC register_conv >>
  simp[word1_condition_eq] >>
  rpt gen_tac >> IF_CASES_TAC >>
  fs[sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
     word1_condition_eq, word1_condition_zero]
QED

Theorem add_one_snoc[local]:
  add_one_bool_ignore_overflow [] = [] ∧
  add_one_bool_ignore_overflow (SNOC b bs) =
    if b then SNOC F (add_one_bool_ignore_overflow bs) else SNOC T bs
Proof
  Cases_on `b` >> simp[sail2_valuesTheory.add_one_bool_ignore_overflow_def] >>
  ntac 2 (simp[Once sail2_valuesTheory.add_one_bool_ignore_overflow_aux_def,
       listTheory.REVERSE_SNOC])
QED

Theorem v2n_add_one[local]:
  ∀bs. v2n (add_one_bool_ignore_overflow bs) =
       if EVERY I bs then 0 else v2n bs + 1
Proof
  Induct using SNOC_INDUCT >> simp[add_one_snoc, v2n] >>
  gen_tac >> Cases_on `x` >> Cases_on `EVERY I bs` >>
  gvs[add_one_snoc, SNOC_APPEND, v2n_APPEND, v2n, listTheory.EVERY_MEM, listTheory.EXISTS_MEM] >>
  asm_rewrite_tac[] >>
  `¬∀e. MEM e bs ⇒ e` by metis_tac[] >>
  asm_rewrite_tac[] >> decide_tac
QED

Theorem v2n_negated[local]:
  ∀bs. v2n (MAP $¬ bs) + v2n bs + 1 = 2 ** LENGTH bs
Proof
  Induct >> simp[v2n, EXP] >> Cases_on `h` >> simp[v2n] >> decide_tac
QED

Theorem v2n_all_ones[local]:
  ∀bs. EVERY I bs ⇔ v2n (MAP $¬ bs) = 0
Proof
  Induct >> simp[v2n] >> Cases_on `h` >> gvs[v2n, EXP_POS]
QED

Theorem add_one_length[local]:
  ∀bs. LENGTH (add_one_bool_ignore_overflow bs) = LENGTH bs
Proof
  Induct using SNOC_INDUCT >> simp[add_one_snoc] >>
  gen_tac >> Cases_on `x` >> simp[LENGTH_SNOC]
QED

Theorem v2w_v2n[local]:
  v2w bs = n2w (v2n bs) : α word
Proof
  simp[v2w_n2w_thm]
QED

Theorem v2w_add_one_negate[local]:
  LENGTH bs = dimindex(:α) ⇒
  (v2w (add_one_bool_ignore_overflow (MAP $¬ bs)) : α word) = -v2w bs
Proof
  strip_tac >>
  `v2n bs < dimword(:α)` by metis_tac[v2n_lt, wordsTheory.dimword_def] >>
  `v2n (MAP $¬ bs) + 1 = dimword(:α) - v2n bs`
    by (mp_tac (Q.SPEC `bs` v2n_negated) >>
        asm_rewrite_tac[wordsTheory.dimword_def] >> decide_tac) >>
  Cases_on `EVERY I (MAP $¬ bs)` >>
  asm_simp_tac bool_ss
    [v2w_v2n, v2n_add_one, wordsTheory.word_2comp_n2w, LESS_MOD] >>
  `MAP $¬ (MAP $¬ bs) = bs` by (POP_ASSUM_LIST (K ALL_TAC) >> Induct_on `bs` >> simp[]) >>
  fs[v2n_all_ones] >> simp[wordsTheory.n2w_dimword]
QED

Theorem integer_subrange_word:
  integer_subrange (z : int) (&dimindex(:α) - 1) 0 : α word = i2w z
Proof
  Cases_on `z` using integerTheory.INT_NUM_CASES >>
  simp[integer_subrange_nat, i2w_pos] >>
  rename1 `integer_subrange (-&n) _ _ = _` >>
  Cases_on `n = 0` >> gvs[integer_subrange_nat, i2w_pos] >>
  `0 + &dimindex(:α) - 1 = &dimindex(:α) - 1 : int ∧
    &dimindex(:α) - 1 - 0 + 1 = &dimindex(:α) : int ∧
    &dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int` by intLib.ARITH_TAC >>
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.bools_of_int_def, sail2_valuesTheory.subrange_list_def,
       sail2_valuesTheory.subrange_list_dec_def, sail2_valuesTheory.subrange_list_inc_def,
       bools_of_nat_w2v, length_w2v, v2w_w2v, add_one_length, integerTheory.int_ge,
       sail2_valuesTheory.nat_of_int_def] >>
  simp[ETA_THM, TAKE_LENGTH_TOO_LONG, add_one_length, length_w2v,
       v2w_add_one_negate, i2w_def] >>
  ACCEPT_TAC (GSYM (ISPEC ``n2w n : α word`` wordsTheory.WORD_NEG_MUL))
QED

Theorem integer_subrange_as_word:
  integer_subrange z hi lo : α word =
  if lo = 0 ∧ hi = &dimindex(:α) - 1 then i2w z
  else get_slice_int (hi - lo + 1) z lo
Proof
  Cases_on `lo = 0 ∧ hi = &dimindex(:α) - 1` >- gvs[integer_subrange_word] >>
  simp[armv9_p1Theory.integer_subrange_def]
QED

Theorem bools_of_int_w2v[local]:
  bools_of_int (&dimindex(:α)) z = w2v (i2w z : α word)
Proof
  Cases_on `z` using integerTheory.INT_NUM_CASES >>
  simp[sail2_valuesTheory.bools_of_int_def, bools_of_nat_w2v, i2w_pos, integerTheory.int_ge] >>
  rename1 `_ = w2v (i2w (-&n) : α word)` >>
  Cases_on `n = 0` >>
  gvs[sail2_valuesTheory.bools_of_int_def, bools_of_nat_w2v, i2w_pos, integerTheory.int_ge] >>
  qmatch_goalsub_abbrev_tac `add_one_bool_ignore_overflow bs` >>
  `LENGTH (add_one_bool_ignore_overflow bs) = dimindex(:α)` by
    simp[Abbr `bs`, add_one_length, length_w2v] >>
  `v2w (add_one_bool_ignore_overflow bs) : α word = i2w (-&n)` by
    (simp[Abbr `bs`, ETA_THM, length_w2v, v2w_add_one_negate, v2w_w2v, i2w_def] >>
     ACCEPT_TAC (GSYM (ISPEC ``n2w n : α word`` wordsTheory.WORD_NEG_MUL))) >>
  qpat_x_assum `v2w (add_one_bool_ignore_overflow bs) = i2w _`
    (mp_tac o AP_TERM ``w2v : α word -> bool list``) >>
  simp[w2v_v2w, fixwidth_id]
QED

Theorem integer_subrange_high64:
  integer_subrange z 127 64 : word64 = (127 >< 64) (i2w z : word128)
Proof
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.subrange_list_def, sail2_valuesTheory.subrange_list_dec_def,
       sail2_valuesTheory.subrange_list_inc_def, sail2_valuesTheory.nat_of_int_def,
       SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:128``] bools_of_int_w2v),
       length_w2v, v2w_w2v] >>
  mp_tac (Q.SPECL [`127`, `64`, `w2v (i2w z : word128)`]
    (INST_TYPE [alpha |-> ``:128``, beta |-> ``:64``] extract_v2w)) >>
  simp[field_def, shiftr_def, length_w2v, v2w_w2v, fixwidth_id_imp, listTheory.LENGTH_TAKE]
QED

Theorem execute_mul_high_word =
  PURE_REWRITE_RULE [integer_subrange_high64]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi_def

Theorem round_towards_zero_neg[local]:
  RoundTowardsZero (-r) = -RoundTowardsZero r
Proof
  Cases_on `r = 0` >- simp[armv9_p1Theory.RoundTowardsZero_def] >>
  `(-r < 0) ⇔ ¬(r < 0)` by
    (simp[realTheory.REAL_NEG_LT0, realTheory.REAL_NOT_LT] >>
     metis_tac[realTheory.REAL_LE_LT, realTheory.REAL_LT_IMP_LE]) >>
  Cases_on `r < 0` >>
  ASM_REWRITE_TAC[armv9_p1Theory.RoundTowardsZero_def,
    intrealTheory.real_of_int_num, intrealTheory.INT_FLOOR_NEG, intrealTheory.INT_CEILING_NEG] >>
  simp[]
QED

Theorem round_towards_zero_positive[local]:
  0 < d ⇒ RoundTowardsZero ((&n : real) / &d) = &(n DIV d)
Proof
  strip_tac >>
  `0 ≤ ((&n : real) / &d)` by simp[realTheory.REAL_LE_DIV, realTheory.REAL_LT] >>
  simp[armv9_p1Theory.RoundTowardsZero_def, GSYM realTheory.REAL_NOT_LE,
       intrealTheory.INT_FLOOR_EQNS, integerTheory.INT_DIV]
QED

Theorem round_towards_zero_quot[local]:
  d ≠ 0 ⇒ RoundTowardsZero (real_of_int n / real_of_int d) = n quot d
Proof
  Cases_on `n` using integerTheory.INT_NUM_CASES >>
  Cases_on `d` using integerTheory.INT_NUM_CASES >>
  simp[realTheory.REAL_DIV_LNEG, realTheory.REAL_DIV_RNEG, intrealTheory.real_of_int_num,
       integerTheory.INT_QUOT_NEG, integerTheory.INT_QUOT,
       round_towards_zero_positive, round_towards_zero_neg,
       arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  simp[armv9_p1Theory.RoundTowardsZero_def, intrealTheory.INT_FLOOR_EQNS]
QED

Theorem round_towards_zero_divide[local]:
  RoundTowardsZero (real_of_int n / real_of_int d) = if d = 0 then 0 else n quot d
Proof
  Cases_on `d = 0` >-
    simp[realTheory.real_div, armv9_p1Theory.RoundTowardsZero_def, intrealTheory.INT_FLOOR_EQNS] >>
  simp[round_towards_zero_quot]
QED

Theorem execute_divide_quot =
  PURE_REWRITE_RULE [round_towards_zero_divide]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_div_def

Theorem shift_reg32:
  (w2w (shift_reg F 0w k x) : word32) = (w2w x : word32) << k ∧
  (w2w (shift_reg F 1w k x) : word32) = (w2w x : word32) >>> k ∧
  (w2w (shift_reg F 2w k x) : word32) = (w2w x : word32) >> k ∧
  (w2w (shift_reg F 3w k x) : word32) =
     (w2w x : word32) >>> k || (w2w x : word32) << (32 - k)
Proof
  simp[shift_reg_def, lane_def, signed_lane_def, lane_size_def] >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.sw2sw, wordsTheory.word_msb_def, wordsTheory.word_or_def,
     wordsTheory.word_lsl_def, wordsTheory.word_lsr_def, wordsTheory.word_asr_def] >>
  Cases_on `k + x' < 64` >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w] >>
  Cases_on `k + x' < 32` >> fs[GSYM arithmeticTheory.NOT_LESS] >> decide_tac
QED

Theorem shift_reg32_result:
  shift_reg F 0w k x = w2w ((w2w x : word32) << k) ∧
  shift_reg F 1w k x = w2w ((w2w x : word32) >>> k) ∧
  shift_reg F 2w k x = w2w ((w2w x : word32) >> k) ∧
  shift_reg F 3w k x = w2w ((w2w x : word32) >>> k || (w2w x : word32) << (32 - k))
Proof
  `∀w : word32. (w2w (w2w w : word64) : word32) = w` by (gen_tac >> blastLib.BBLAST_TAC) >>
  `∀sh. w2w (w2w (shift_reg F sh k x) : word32) = shift_reg F sh k x`
    by simp[shift_reg_def, lane_def] >>
  metis_tac[shift_reg32]
QED

Theorem amount_top_bit:
  (amount : word6) ' 5 ⇔ word_bit 5 amount
Proof
  simp[wordsTheory.word_bit_def]
QED

Theorem ror_nonnegative:
  ROR (x : α word) (&n) = x #>> n
Proof
  `0 < dimindex(:α)` by simp[] >>
  `n MOD dimindex(:α) < dimindex(:α)` by simp[] >>
  `(&dimindex(:α) − &(n MOD dimindex(:α)) : int) = &(dimindex(:α) − n MOD dimindex(:α))`
    by (irule integerTheory.INT_SUB >> simp[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `n = 0` >- simp[armv9_p1Theory.ROR_def, wordsTheory.SHIFT_ZERO] >>
  simp[armv9_p1Theory.ROR_def, wordsTheory.word_len_def, integerTheory.INT_MOD] >>
  simp[
       sail2_operators_mwordsTheory.or_vec_def,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operators_mwordsTheory.shiftl_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.int_ge] >>
  simp[Once word_ror_alt, Once wordsTheory.WORD_OR_COMM]
QED

Theorem zero_flag_word[local]:
  IsZeroBit (w : α word) = (v2w [w = 0w] : word1)
Proof
  simp[armv9_p1Theory.IsZeroBit_def, armv9_p1Theory.IsZero_def,
       sail2_operators_mwordsTheory.zeros_def] >>
  Cases_on `w = 0w` >> simp[v2w_F, v2w_T]
QED

Theorem logical_flag_slices[local]:
  let f = concat_vec (concat_vec (v2w [n] : word1) (v2w [z] : word1) : word2)
              (0w : word2) : word4
  in (subrange_vec_dec f 3 3 : word1) = v2w [n] ∧
     (subrange_vec_dec f 2 2 : word1) = v2w [z] ∧
     (subrange_vec_dec f 1 1 : word1) = 0w ∧
     (subrange_vec_dec f 0 0 : word1) = 0w
Proof
  Cases_on `n` >> Cases_on `z` >> REWRITE_TAC[LET_THM, v2w_T, v2w_F] >> EVAL_TAC
QED

Theorem size_itself_dimindex[local]:
  size_itself_int (size : α itself) = &dimindex(:α)
Proof
  simp[sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def]
QED

Theorem execute_logical_shifted_word =
  SIMP_RULE bool_ss [LET_THM, size_itself_dimindex, zero_flag_word,
    vec_of_bits_msb, SIMP_RULE bool_ss [LET_THM] logical_flag_slices]
    armv9_p25Theory.execute_aarch64_instrs_integer_logical_shiftedreg_def

Theorem foreachE_rw[local] =
  fst (Defn.tprove_no_defn
    ((sail2_monadic_combinatorsTheory.foreachE_def,
      sail2_monadic_combinatorsTheory.foreachE_ind),
     WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))

Theorem vec_of_bits_at[local]:
  k < dimindex(:α) ⇒
  ((vec_of_bits [access_vec_dec (w : α word) (&k)] : word1) = 1w ⇔ word_bit k w)
Proof
  strip_tac >>
  `&dimindex(:α) - 1 - &k = &(dimindex(:α) - 1 - k) : int` by intLib.ARITH_TAC >>
  `dimindex(:α) - 1 - (dimindex(:α) - 1 - k) = k` by decide_tac >>
  `dimindex(:α) - 1 - k < dimindex(:α)` by decide_tac >>
  simp[access_vec_dec_word, sail2_valuesTheory.nat_of_int_def, wordsTheory.word_bit_def] >>
  Cases_on `w ' k` >> simp[sail2_valuesTheory.bitU_of_bool_def] >> EVAL_TAC >> simp[]
QED

Theorem descending_indices[local]:
  index_list (&0 - 1) 0 (-1) = [] ∧
  index_list (&(SUC n) - 1) 0 (-1) = &n :: index_list (&n - 1) 0 (-1)
Proof
  `&(SUC n) - 1 = &n : int` by
    (REWRITE_TAC[arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  ASM_REWRITE_TAC[] >> CONJ_TAC >>
  CONV_TAC (LHS_CONV (REWR_CONV (SPEC_ALL sail2_valuesAuxiliaryTheory.index_list_rw))) >>
  simp[integerTheory.int_sub]
QED

Theorem highest_set_bit_loop[local]:
  n ≤ dimindex(:α) ∧ n ≤ dimindex(:64) ⇒
  pure_early_return
    (either_bind
       (foreachE (index_list (&n - 1) 0 (-1)) ()
          (λi u. if (vec_of_bits [access_vec_dec (w : α word) i] : word1) = 1w
                  then INL i else INR ()))
       (λu. INR (-1))) = &n - &(leading_zeros n (w2w w)) - 1
Proof
  Induct_on `n` >- simp[descending_indices, Once foreachE_rw,
    sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def, leading_zeros_def] >>
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss [descending_indices, Once foreachE_rw,
    sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def,
    leading_zeros_def] >>
  `n < dimindex(:α) ∧ n < dimindex(:64)` by decide_tac >>
  simp[vec_of_bits_at, wordsTheory.word_bit_def, wordsTheory.w2w] >>
  Cases_on `w ' n` >> gvs[sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def] >>
  REWRITE_TAC[arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC
QED

Theorem count_leading_zero_bits[local]:
  dimindex(:α) ≤ 64 ⇒
  CountLeadingZeroBits (w : α word) = &(leading_zeros (dimindex(:α)) (w2w w))
Proof
  strip_tac >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [armv9_p1Theory.CountLeadingZeroBits_def, armv9_p1Theory.HighestSetBit_def,
     wordsTheory.word_len_def, LET_THM, highest_set_bit_loop] >> intLib.ARITH_TAC
QED

Theorem count_leading_zero_bits_word:
  CountLeadingZeroBits (w : α word) =
    if dimindex(:α) ≤ 64 then &(leading_zeros (dimindex(:α)) (w2w w))
    else &dimindex(:α) - (HighestSetBit w + 1)
Proof
  Cases_on `dimindex(:α) ≤ 64` >>
  simp[count_leading_zero_bits, armv9_p1Theory.CountLeadingZeroBits_def, wordsTheory.word_len_def]
QED

Theorem leading_zeros_cong[local]:
  (∀i. i < k ⇒ word_bit i x = word_bit i y) ⇒ leading_zeros k x = leading_zeros k y
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> strip_tac >>
  `word_bit k x = word_bit k y` by metis_tac[prim_recTheory.LESS_SUC_REFL] >>
  `∀i. i < k ⇒ word_bit i x = word_bit i y`
    by metis_tac[LESS_TRANS, prim_recTheory.LESS_SUC_REFL] >>
  simp[]
QED

Theorem clear_top_xor[local]:
  dimindex(:α) ≤ 64 ⇒
  leading_zeros (dimindex(:α)) (w2w ((w : α word) >>> 1 ??
    update_vec_dec w (&dimindex(:α) - 1) B0)) =
  SUC (leading_zeros (dimindex(:α) - 1) (w2w (w ?? w >>> 1)))
Proof
  strip_tac >>
  `0 < dimindex(:α)` by simp[] >>
  `&dimindex(:α) - 1 = &(dimindex(:α) - 1) : int` by intLib.ARITH_TAC >>
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
       sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
       sail2_valuesTheory.update_mword_dec_def, sail2_valuesTheory.update_mword_bool_dec_def,
       sail2_valuesTheory.maybe_failwith_def, EVAL ``bool_of_bitU B0``,
       sail2_valuesTheory.nat_of_int_def] >>
  `dimindex(:α) = SUC (dimindex(:α) - 1)` by decide_tac >>
  qpat_x_assum `dimindex(:α) = SUC _`
    (fn th => CONV_TAC (LHS_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp[leading_zeros_def] >>
  `dimindex(:α) - 1 < dimindex(:α) ∧ dimindex(:α) - 1 < 64 ∧
    dimindex(:α) - 1 + 1 = dimindex(:α)` by decide_tac >>
  `dimindex(:α) - 1 < dimindex(:64)` by simp[] >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_xor_def,
     wordsTheory.word_lsr_def, fcpTheory.FCP_UPDATE_def] >>
  irule leading_zeros_cong >> rpt strip_tac >>
  `i < dimindex(:α) ∧ i < 64 ∧ dimindex(:α) - 1 ≠ i` by decide_tac >>
  `i < dimindex(:64)` by simp[] >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_xor_def,
     fcpTheory.FCP_UPDATE_def, EQ_SYM_EQ]
QED

Theorem count_leading_sign_bits_word:
  CountLeadingSignBits (w : α word) =
    if dimindex(:α) ≤ 64 then &(leading_zeros (dimindex(:α) - 1) (w2w (w ?? w >>> 1)))
    else CountLeadingZeroBits (w >>> 1 ?? update_vec_dec w (&dimindex(:α) - 1) B0) - 1
Proof
  Cases_on `dimindex(:α) ≤ 64` >>
  simp[armv9_p25Theory.CountLeadingSignBits_def, wordsTheory.word_len_def, LET_THM,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operators_mwordsTheory.xor_vec_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_valuesTheory.nat_of_int_def,
       count_leading_zero_bits_word, clear_top_xor] >>
  REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC
QED

Theorem index_list_up[local]:
  ∀k. index_list (&k) (&(k + n) - 1) 1 = GENLIST (λj. &(k + j)) n
Proof
  Induct_on `n` >> gen_tac >-
    (`¬(&k ≤ &k - 1 : int)` by intLib.ARITH_TAC >>
     ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw] >> simp[]) >>
  ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw, GENLIST_CONS] >>
  `(&k : int) ≤ &(k + SUC n) - 1`
    by (REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  `&k + 1 = &(SUC k) : int` by simp[ADD1, integerTheory.INT_ADD] >>
  `k + SUC n = SUC k + n` by decide_tac >>
  qpat_x_assum `∀k. index_list _ _ _ = _` (mp_tac o Q.SPEC `SUC k`) >>
  simp[combinTheory.o_DEF, ADD1, AC ADD_ASSOC ADD_COMM, GENLIST_FUN_EQ] >> decide_tac
QED

Theorem foreach_foldl[local]:
  ∀acc. foreach xs acc f = FOLDL (λa x. f x a) acc xs
Proof
  Induct_on `xs` >> simp[Once sail2_valuesTheory.foreach_def]
QED

Theorem access_vec_dec_in_range[local]:
  n < dimindex(:α) ⇒ access_vec_dec (w : α word) (&n) = bitU_of_bool (word_bit n w)
Proof
  strip_tac >>
  `&dimindex(:α) - 1 - &n = &(dimindex(:α) - 1 - n) : int` by intLib.ARITH_TAC >>
  `dimindex(:α) - 1 - (dimindex(:α) - 1 - n) = n ∧
    dimindex(:α) - 1 - n < dimindex(:α)` by decide_tac >>
  simp[access_vec_dec_word, sail2_valuesTheory.nat_of_int_def, wordsTheory.word_bit_def]
QED

Theorem reverse_update[local]:
  n < dimindex(:α) ⇒
  update_vec_dec (out : α word) (&dimindex(:α) - &n - 1)
    (Bit (vec_of_bits [access_vec_dec (w : α word) (&n)] : word1)) =
  $:+ (dimindex(:α) - 1 - n) (word_bit n w) out
Proof
  strip_tac >>
  `&dimindex(:α) - &n - 1 = &(dimindex(:α) - 1 - n) : int` by intLib.ARITH_TAC >>
  simp[access_vec_dec_in_range] >>
  Cases_on `word_bit n w` >>
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
       sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
       sail2_valuesTheory.update_mword_dec_def, sail2_valuesTheory.update_mword_bool_dec_def,
       sail2_valuesTheory.maybe_failwith_def, sail2_valuesTheory.bitU_of_bool_def,
       sail2_valuesTheory.nat_of_int_def,
       EVAL ``bool_of_bitU (Bit (vec_of_bits [B0] : word1))``,
       EVAL ``bool_of_bitU (Bit (vec_of_bits [B1] : word1))``]
QED

Theorem reverse_fold[local]:
  n ≤ dimindex(:α) ∧ k < dimindex(:α) ⇒
  FOLDL
    (λ(out : α word) i. update_vec_dec out (&dimindex(:α) - i - 1)
      (Bit (vec_of_bits [access_vec_dec (w : α word) i] : word1)))
    acc (GENLIST (λi. &i) n) ' k =
  if dimindex(:α) - 1 - k < n then w ' (dimindex(:α) - 1 - k) else acc ' k
Proof
  Induct_on `n` >- simp[] >>
  SIMP_TAC bool_ss [GENLIST, SNOC_APPEND, rich_listTheory.FOLDL_APPEND, FOLDL] >>
  strip_tac >>
  `n < dimindex(:α) ∧ n ≤ dimindex(:α) ∧ n ≤ dimindex(:α) - 1` by decide_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [reverse_update, fcpTheory.FCP_UPDATE_def, wordsTheory.word_bit_def] >>
  `dimindex(:α) - 1 - n = k ⇔ dimindex(:α) - 1 - k = n` by decide_tac >>
  Cases_on `dimindex(:α) - 1 - k < n` >>
  Cases_on `dimindex(:α) - 1 - k = n` >>
  ASM_SIMP_TAC bool_ss [DECIDE ``j < SUC n ⇔ j < n ∨ j = n``] >>
  decide_tac
QED

Theorem reverse_foreach_word[local]:
  foreach (index_list 0 (&dimindex(:α) - 1) 1) (acc : α word)
    (λi out. update_vec_dec out (&dimindex(:α) - i - 1)
      (Bit (vec_of_bits [access_vec_dec (w : α word) i] : word1))) = word_reverse w
Proof
  `index_list 0 (&dimindex(:α) - 1) 1 = GENLIST (λi. &i) (dimindex(:α))` by
    (mp_tac (Q.SPEC `0` (Q.INST [`n` |-> `dimindex(:α)`] index_list_up)) >> simp[]) >>
  simp[foreach_foldl, GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `dimindex(:α) - 1 - x < dimindex(:α)` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss) [reverse_fold, wordsTheory.word_reverse_def]
QED

Theorem bit_reverse_word:
  BitReverse (w : α word) = returnS (word_reverse w)
Proof
  simp[armv9_p3Theory.BitReverse_def, LET_THM, wordsTheory.word_len_def,
       reverse_foreach_word, undefined_overrideTheory.undefined_bitvector0_def,
       sail2_concurrency_interfaceTheory.bind_def, FUN_EQ_THM,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem execute_rbit_word =
  SIMP_RULE bool_ss [LET_THM, size_itself_dimindex, reverse_foreach_word,
    intLib.ARITH_PROVE ``(x : int) - 1 - i = x - i - 1``]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_rbit_def
