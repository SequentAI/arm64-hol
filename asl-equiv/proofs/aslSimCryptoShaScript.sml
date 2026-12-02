Theory aslSimCryptoSha
Ancestors aslSimCryptoLemmas aslMemLemmas arm64Crypto arm64Isa arm64Asl aslLemmas
Libs aslSimCryptoLib wordsLib

open aslSimCryptoLib

val sha_simps =
  [sha_two_value_def, sha_three_value_def, sha256_schedule0_def, sha256_schedule1_def,
   sha256_sigma_schedule0_def, sha256_sigma_schedule1_def, lane32_def, lanes32_def,
   rol32_def, crypto_write128, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
   bitstringTheory.word_ror_alt]

Theorem asl_sim_sha1h[local]:
  asl_sim_both (ShaTwo 0w d n)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC (LET_THM :: sha_simps) >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_sha1su1[local]:
  asl_sim_both (ShaTwo 1w d n)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_insert_lanes32, crypto_lane_extract, sha_two_value_def,
    rol32_def, LET_THM, bitstringTheory.word_ror_alt, wordsTheory.WORD_XOR_COMM]
QED

Theorem asl_sim_sha256su0[local]:
  asl_sim_both (ShaTwo 2w d n)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_concat_shift32, crypto_insert_lanes32] >>
  CRYPTO_VALUE_TAC [crypto_lane_extract, sha_two_value_def, sha256_schedule0_def,
    sha256_sigma_schedule0_def, LET_THM, bitstringTheory.word_ror_alt,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM]
QED

Theorem asl_sim_sha1su0[local]:
  asl_sim_both (ShaThree 3w d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC (LET_THM :: sha_simps) >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_sha256su1[local]:
  asl_sim_both (ShaThree 6w d n m)
Proof
  START_CRYPTO_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >> VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [crypto_concat_shift32, crypto_insert_lanes32] >>
  CRYPTO_VALUE_TAC [wordsTheory.WORD_EXTRACT_COMP_THM, crypto_extract_insert,
    crypto_extract_disjoint, crypto_extract_disjoint_low, vreg_read_write_low] >>
  CRYPTO_VALUE_TAC [crypto_lane_extract, sha_three_value_def, sha256_schedule1_def,
    sha256_sigma_schedule1_def, LET_THM, bitstringTheory.word_ror_alt,
    AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem sha1_rotate[local]:
  ((159 >< 128) ((((y:word32) @@ (x:word128)) : 160 word) #>> 128) : word32) = lane32 3 x ∧
  ((127 >< 0) (((y @@ x) : 160 word) #>> 128) : word128) = lanes32 y (lane32 0 x) (lane32 1 x) (lane32 2 x)
Proof
  simp[LET_THM, lane32_def, lanes32_def, bitstringTheory.word_ror_alt] >>
  blastLib.BBLAST_TAC
QED

Theorem sha256_rotate[local]:
  ((255 >< 128) ((((y:word128) @@ (x:word128)) : 256 word) #>> 224) : word128) =
    lanes32 (lane32 3 x) (lane32 0 y) (lane32 1 y) (lane32 2 y) ∧
  ((127 >< 0) (((y @@ x) : 256 word) #>> 224) : word128) =
    lanes32 (lane32 3 y) (lane32 0 x) (lane32 1 x) (lane32 2 x)
Proof
  simp[LET_THM, lane32_def, lanes32_def, bitstringTheory.word_ror_alt] >>
  blastLib.BBLAST_TAC
QED

Theorem sha_lane_update[local]:
  word_modify (λi. COND (32 ≤ i ∧ i ≤ 63) ((b:word32) ' (i - 32))) (x:word128) =
    lanes32 (lane32 0 x) b (lane32 2 x) (lane32 3 x) ∧
  word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) ((t:word32) ' (i - 96))) x =
    lanes32 (lane32 0 x) (lane32 1 x) (lane32 2 x) t
Proof
  simp[lane32_def, lanes32_def] >> blastLib.BBLAST_TAC
QED

val NORMALIZE_SHA_LANES_TAC =
  memo_crypto_rewrite [sha1_rotate, sha256_rotate, sha_lane_update, crypto_lane_extract,
                       crypto_read_lanes32]

Theorem sha_low_lane[local]:
  lane32 0 (w:word128) = (w2w w : word32)
Proof
  simp[lane32_def]
QED

val sha_value_ss = bool_ss ++ wordsLib.SIZES_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss

fun memo_sha_simp ths =
  Conv.memoize SOME (Redblackmap.mkDict Term.compare) (K true) UNCHANGED
    (SIMP_CONV sha_value_ss ths)

val SHA_ROUNDS_TAC =
  CONV_TAC (RHS_CONV (memo_sha_simp
    [get_vec, sha_three_value_def, numLib.SUC_RULE sha1_hash_def,
     numLib.SUC_RULE sha256_hash_def, LET_THM, crypto_read_lanes32, crypto_lane32_shift]))

Theorem sha_hash_write_bits[local]:
  (2047 -- 0) (v:word128) = v ∧ (2047 -- 0) (z:2048 word) = z
Proof
  conj_tac >> irule wordsTheory.WORD_ALL_BITS >> EVAL_TAC
QED

val FINISH_SHA_VALUE_TAC =
  CONV_TAC (memo_sha_simp
    [sha1_function_def, sha256_sigma0_def, sha256_sigma1_def,
     rol32_def, sha_low_lane, wordsTheory.w2w_w2w, wordsTheory.w2w_id,
     wordsTheory.WORD_AND_COMM,
     AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM,
     AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]) >>
  memo_crypto_rewrite [sha_hash_write_bits, crypto_write128] >>
  TRY REFL_TAC

val _ = aslEvalLib.rounds_per_step := 1

val READ_STEP_TAC = crypto_read_step []

val WRITE_STEP_TAC = Lib.with_flag (aslEvalLib.rounds_per_step, 4) STEP_TAC

Theorem asl_sim_sha1c[local]:
  asl_sim_both (ShaThree 0w d n m)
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
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  NORMALIZE_SHA_LANES_TAC >>
  SHA_ROUNDS_TAC >>
  FINISH_SHA_VALUE_TAC
QED

Theorem asl_sim_sha1p[local]:
  asl_sim_both (ShaThree 1w d n m)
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
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  NORMALIZE_SHA_LANES_TAC >>
  SHA_ROUNDS_TAC >>
  FINISH_SHA_VALUE_TAC
QED

Theorem asl_sim_sha1m[local]:
  asl_sim_both (ShaThree 2w d n m)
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
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  NORMALIZE_SHA_LANES_TAC >>
  SHA_ROUNDS_TAC >>
  FINISH_SHA_VALUE_TAC
QED

val foreachM = ``sail2_monadic_combinators$foreachM``

fun HIDE_SHA256_ROUND_TAC (goal as (asms, g)) =
  let
    val vars = free_varsl (g :: asms)
    fun round_inputs t =
      case strip_comb t of
        (f, [_, state, _]) =>
          if same_const f foreachM andalso List.all (fn v => tmem v vars) (free_vars state) then
            (case pairSyntax.strip_pair state of [_, _, _, x, y] => [x, y] | _ => [])
          else []
      | _ => []
    val terms = case total (find_term (not o null o round_inputs)) g of
                  SOME t => round_inputs t
                | NONE => []
    fun hide t (goal as (asms, g)) =
      let val name = variant (free_varsl (g :: asms)) (mk_var ("sha256_lanes", type_of t))
      in markerLib.ABBREV_TAC (mk_eq (name, t)) goal end
  in
    MAP_EVERY hide (List.filter (not o is_var) terms) goal
  end

fun SHA256_READ_STEP_TAC goal =
  let
    val remaining = ref 1
    fun stop c =
      same_const c foreachM andalso
      (if !remaining = 0 then true else (remaining := !remaining - 1; false))
  in
    (Lib.with_flag (computeLib.stoppers, SOME stop) READ_STEP_TAC >>
     NORMALIZE_SHA_LANES_TAC >> HIDE_SHA256_ROUND_TAC) goal
  end

Theorem sha256_vreg_index[local]:
  (if (32:int) - 1 - &w2n (r:word5) < 0 then 0
   else Num (ABS (32 - 1 - &w2n r))) = 31 - w2n r
Proof
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss)
    [aslLemmasTheory.Num_ABS_31_w2n, vreg_index_nonneg]
QED

Theorem sha256_logic[local]:
  sha1_function 0w x y z = (y ?? z) && x ?? z ∧
  sha1_function 2w x y z = (x && y) || ((x || y) && z)
Proof
  simp[sha1_function_def]
QED

Theorem sha256_narrow[local]:
  (w2w (w2w (v:word128):2048 word) : word128) = v
Proof
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.w2w_w2w, sha_hash_write_bits, wordsTheory.w2w_id]
QED

val FINISH_SHA256_VALUE_TAC =
  memo_crypto_rewrite [sha256_logic, sha256_sigma0_def, sha256_sigma1_def,
    sha256_narrow, sha_hash_write_bits, crypto_write128, wordsTheory.w2w_id,
    wordsTheory.WORD_XOR_ASSOC, wordsTheory.WORD_ADD_ASSOC] >>
  TRY REFL_TAC

fun EXPAND_SHA256_TAC (goal as (asms, _)) =
  let
    val abbreviations = List.filter (can (match_term ``Abbrev p``)) asms
    val equations = map (PURE_REWRITE_RULE [markerTheory.Abbrev_def] o ASSUME) abbreviations
  in
    memo_crypto_rewrite (equations @ crypto_vreg_rewrites asms @
      [sha256_vreg_index, sha256_rotate, sha_lane_update, crypto_lane_extract, crypto_read_lanes32]) goal
  end

Theorem asl_sim_sha256h[local]:
  asl_sim_both (ShaThree 4w d n m)
Proof
  START_CRYPTO_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  EXPAND_SHA256_TAC >>
  SHA_ROUNDS_TAC >>
  FINISH_SHA256_VALUE_TAC
QED

Theorem asl_sim_sha256h2[local]:
  asl_sim_both (ShaThree 5w d n m)
Proof
  START_CRYPTO_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >> SHA256_READ_STEP_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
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
  EXPAND_SHA256_TAC >>
  SHA_ROUNDS_TAC >>
  FINISH_SHA256_VALUE_TAC
QED

Theorem asl_sim_sha_two:
  asl_sim_both (ShaTwo opc d n)
Proof
  wordsLib.Cases_on_word_value `opc` >>
  simp[asl_sim_sha1h, asl_sim_sha1su1, asl_sim_sha256su0] >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED


Theorem asl_sim_sha_three:
  asl_sim_both (ShaThree opc d n m)
Proof
  wordsLib.Cases_on_word_value `opc` >>
  simp[asl_sim_sha1c, asl_sim_sha1p, asl_sim_sha1m, asl_sim_sha1su0, asl_sim_sha256h,
       asl_sim_sha256h2, asl_sim_sha256su1, asl_sim_both_def, asl_sim_def,
       asl_sim_full_def, encode_def]
QED
