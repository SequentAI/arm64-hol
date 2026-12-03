Theory aslSimCryptoAes
Ancestors aslSimCryptoLemmas arm64Crypto arm64Isa arm64Asl RoundOp tables Mult armv9_p3
Libs aslSimCryptoLib wordsLib

open aslSimCryptoLib

open wordsTheory
open RoundOpTheory

val byte_ss = bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss

val byte_eq = Q.prove (
  `(x:word128) = y ⇔ ^(list_mk_conj (List.tabulate (16, fn i =>
      let
        val hi = numSyntax.term_of_int (8 * i + 7)
        val lo = numSyntax.term_of_int (8 * i)
      in ``((^hi >< ^lo) (x:word128) : word8) = (^hi >< ^lo) (y:word128)`` end)))`,
  blastLib.BBLAST_TAC)

val multiply_byte =
  computeLib.WEAK_CBV_CONV (computeLib.new_compset [MultTheory.mult_tables])

fun byte_table def box =
  let
    val raw_table = rand (rhs (concl (SPEC_ALL def)))
    val table = rand (concl (aslEvalLib.EXEC raw_table))
    val equation = ``sail2_operators_mwords$slice ^table (&w2n (b:word8) * 8) 8 = ^box b``
  in
    prove (equation,
      wordsLib.Cases_on_word_value `b` >>
      CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
      CONV_TAC (RHS_CONV multiply_byte) >> EVAL_TAC)
  end

val aes_sbox = byte_table armv9_p3Theory.AESSubBytes_def ``tables$Sbox``
val aes_inv_sbox = byte_table armv9_p3Theory.AESInvSubBytes_def ``tables$InvSbox``

val concrete_eval = computeLib.WEAK_CBV_CONV (!aslEvalLib.exec_compset)

fun packed_table_def def =
  CONV_RULE (RHS_CONV (RAND_CONV concrete_eval)) (SPEC_ALL def)

val aes_sub_bytes_packed = packed_table_def armv9_p3Theory.AESSubBytes_def
val aes_inv_sub_bytes_packed = packed_table_def armv9_p3Theory.AESInvSubBytes_def

fun fixed_slice t =
  let
    val (_, [_, start, width]) = strip_comb t
  in
    if intSyntax.is_int_literal start andalso intSyntax.is_int_literal width
    then concrete_eval t
    else raise UNCHANGED
  end

val slice = ``sail2_operators_mwords$slice``

fun use_byte_tables tables =
  aslEvalLib.exec_compset := aslEvalLib.exec_cmp_with [slice]
    (fn cmp => computeLib.scrub_const cmp slice
      |> computeLib.add_thms tables
      |> computeLib.add_conv (slice, 3, fixed_slice))

val _ = use_byte_tables [aes_sbox, aes_inv_sbox]

val pack_simps =
  [aes_to_vector_def, aes_pack_column_def, vector_to_aes_def,
   from_state_def, to_state_def, LET_THM]

val concat_extract_memo = ref (Redblackmap.mkDict Term.compare : (term, thm) Redblackmap.dict)

fun BYTE_CONCAT_CONV t =
  let
    val (h, l, w, ty) = wordsSyntax.dest_word_extract t
    val (hi, lo) = wordsSyntax.dest_word_concat w
    val width = Arbnum.toInt (wordsSyntax.size_of lo)
    val high = numSyntax.int_of_term h
    val low = numSyntax.int_of_term l
    val a = mk_var ("high_byte_part", type_of hi)
    val b = mk_var ("low_byte_part", type_of lo)
    val pat = wordsSyntax.mk_word_extract
      (h, l, list_mk_comb (#1 (strip_comb w), [a, b]), ty)
    val out =
      if high < width then wordsSyntax.mk_word_extract (h, l, b, ty)
      else if low >= width then
        wordsSyntax.mk_word_extract (numSyntax.term_of_int (high - width),
                                    numSyntax.term_of_int (low - width), a, ty)
      else raise UNCHANGED
    val th =
      case Redblackmap.peek (!concat_extract_memo, pat) of
        SOME th => th
      | NONE =>
          let val th = blastLib.BBLAST_PROVE (mk_eq (pat, out))
          in concat_extract_memo := Redblackmap.insert (!concat_extract_memo, pat, th); th end
  in
    INST [a |-> hi, b |-> lo] th
  end

val byte_extract_tac =
  simp_tac byte_ss
    [crypto_extract_insert, crypto_extract_disjoint, crypto_extract_disjoint_low,
     aslMemLemmasTheory.vreg_read_write_low, WORD_EXTRACT_COMP_THM, EXTRACT_CONCAT,
     EXTRACT_ALL_BITS, w2w_id]

Theorem aes_sub_bytes[local]:
  AESSubBytes x = returnS (aes_to_vector (SubBytes (vector_to_aes x)))
Proof
  ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [aes_sub_bytes_packed] >>
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  CONV_TAC (RHS_CONV aslEvalLib.EXEC) >>
  simp (aes_sbox :: SubBytes_def :: genSubBytes_def :: pack_simps) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac
QED

Theorem aes_inv_sub_bytes[local]:
  AESInvSubBytes x = returnS (aes_to_vector (InvSubBytes (vector_to_aes x)))
Proof
  ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [aes_inv_sub_bytes_packed] >>
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  CONV_TAC (RHS_CONV aslEvalLib.EXEC) >>
  simp (aes_inv_sbox :: InvSubBytes_def :: genSubBytes_def :: pack_simps) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac
QED

Theorem aes_shift_rows[local]:
  AESShiftRows x = aes_to_vector (ShiftRows (vector_to_aes x))
Proof
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  simp_tac byte_ss (ShiftRows_def :: pack_simps) >>
  CONV_TAC (RHS_CONV pairLib.PAIRED_BETA_CONV) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac
QED

Theorem aes_inv_shift_rows[local]:
  AESInvShiftRows x = aes_to_vector (InvShiftRows (vector_to_aes x))
Proof
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  simp_tac byte_ss (InvShiftRows_def :: pack_simps) >>
  CONV_TAC (RHS_CONV pairLib.PAIRED_BETA_CONV) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac
QED

val mix_tables =
  [(armv9_p3Theory.FFmul02_def, ``2w:word8``),
   (armv9_p3Theory.FFmul03_def, ``3w:word8``),
   (armv9_p3Theory.FFmul09_def, ``9w:word8``),
   (armv9_p3Theory.FFmul0B_def, ``11w:word8``),
   (armv9_p3Theory.FFmul0D_def, ``13w:word8``),
   (armv9_p3Theory.FFmul0E_def, ``14w:word8``)]
  |> map (fn (def, c) => (def, mk_comb (``Mult$**``, c)))

val _ = use_byte_tables (map (fn (def, box) => byte_table def box) mix_tables)

val mix_multipliers =
  map (fn (def, box) =>
        let val (f, _) = strip_comb (lhs (concl (SPEC_ALL def)))
        in
          Q.prove (`^f (b:word8) = ^box b`,
            PURE_ONCE_REWRITE_TAC [packed_table_def def] >>
            CONV_TAC (LHS_CONV aslEvalLib.EXEC) >> REFL_TAC)
        end)
      mix_tables

val _ = use_crypto_equations mix_multipliers

Theorem aes_mix_columns[local]:
  AESMixColumns x = returnS (aes_to_vector (MixColumns (vector_to_aes x)))
Proof
  ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  CONV_TAC (RHS_CONV aslEvalLib.EXEC) >>
  simp ([MixColumns_def, genMixColumns_def, MultCol_def] @ pack_simps @ mix_multipliers) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac >>
  simp_tac byte_ss [AC WORD_XOR_ASSOC WORD_XOR_COMM]
QED

Theorem aes_inv_mix_columns[local]:
  AESInvMixColumns x = returnS (aes_to_vector (InvMixColumns (vector_to_aes x)))
Proof
  ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
  CONV_TAC (LHS_CONV aslEvalLib.EXEC) >>
  CONV_TAC (RHS_CONV aslEvalLib.EXEC) >>
  simp ([InvMixColumns_def, genMixColumns_def, InvMultCol_def] @ pack_simps @ mix_multipliers) >>
  ONCE_REWRITE_TAC [byte_eq] >>
  byte_extract_tac >>
  CONV_TAC (TOP_DEPTH_CONV BYTE_CONCAT_CONV) >>
  byte_extract_tac >>
  simp_tac byte_ss [AC WORD_XOR_ASSOC WORD_XOR_COMM]
QED

val aes_equations =
  [aes_sub_bytes, aes_inv_sub_bytes, aes_shift_rows, aes_inv_shift_rows,
   aes_mix_columns, aes_inv_mix_columns]

val _ = use_crypto_equations aes_equations
val _ = aslEvalLib.rounds_per_step := 1
val READ_STEP_TAC = crypto_read_step aes_equations
val WRITE_STEP_TAC = Lib.with_flag (aslEvalLib.rounds_per_step, 4) STEP_TAC

Theorem asl_sim_aese[local]:
  asl_sim_both (Aes Aese d n)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >> NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [aes_value_def, vector_to_aes_aes_to_vector, wordsTheory.WORD_XOR_COMM]
QED


Theorem asl_sim_aesd[local]:
  asl_sim_both (Aes Aesd d n)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >> NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [aes_value_def, vector_to_aes_aes_to_vector, wordsTheory.WORD_XOR_COMM]
QED


Theorem asl_sim_aesmc[local]:
  asl_sim_both (Aes Aesmc d n)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >> NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [aes_value_def, vector_to_aes_aes_to_vector, wordsTheory.WORD_XOR_COMM]
QED


Theorem asl_sim_aesimc[local]:
  asl_sim_both (Aes Aesimc d n)
Proof
  START_CRYPTO_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >> READ_STEP_TAC >>
  NONSECURE_VREG_TAC >> HIDE_VREG_RESULT_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >> WRITE_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >> NORMALIZE_VREG_INDEX_TAC >>
  CRYPTO_VALUE_TAC [aes_value_def, vector_to_aes_aes_to_vector, wordsTheory.WORD_XOR_COMM]
QED


Theorem asl_sim_aes:
  asl_sim_both (Aes opn d n)
Proof
  Cases_on `opn` >> simp[asl_sim_aese, asl_sim_aesd, asl_sim_aesmc, asl_sim_aesimc]
QED
