structure aslSimCryptoLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory arm64IsaTheory aslStepTheory aslLemmasTheory
open aslMemLemmasTheory aslSimCryptoLemmasTheory

val _ = aslEvalLib.exec_compset := aslMemLib.mem_cmp

fun crypto_compset excluded ths =
  aslEvalLib.exec_cmp_with excluded
    (computeLib.add_thms (ths @
      [Num_ABS_31_w2n, vreg_index_lt, vreg_index_nonneg, listTheory.LENGTH_LUPDATE,
       LUPDATE_LUPDATE_same, combinTheory.I_THM, integer_wordTheory.i2w_pos]))

fun crypto_equation_head th = fst (strip_comb (lhs (concl (SPEC_ALL th))))

fun use_crypto_equations ths =
  aslEvalLib.exec_compset := crypto_compset (map crypto_equation_head ths) ths

val STEP_TAC : tactic = fn (asms, g) =>
  if is_exists g then aslEvalLib.EXEC_STEP_TAC (asms, g) else ALL_TAC (asms, g)

val v_set = ``armv9_p2$V_set``

fun vreg_result (asms, g) =
  let
    val vars = free_varsl (g :: asms)
    fun write t =
      case strip_comb t of
        (f, [_, _, _]) => same_const f v_set andalso List.all (fn v => tmem v vars) (free_vars t)
      | _ => false
  in
    rand (find_term write g)
  end

fun crypto_read_step ths =
  let val cmp = crypto_compset (v_set :: map crypto_equation_head ths) ths
  in
    fn g => if can vreg_result g then ALL_TAC g
            else Lib.with_flag (aslEvalLib.exec_compset, cmp) STEP_TAC g
  end

val HIDE_VREG_RESULT_TAC : tactic = fn (asms, g) =>
  let
    val value = vreg_result (asms, g)
    val result = variant (free_varsl (g :: asms)) (mk_var ("crypto_result", type_of value))
  in
    markerLib.ABBREV_TAC (mk_eq (result, value)) (asms, g)
  end

val START_CRYPTO_TAC =
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac crypto_vreg_read >>
  imp_res_tac crypto_vreg_read32 >>
  TRY (`((34 >< 34) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) @@
        ((27 >< 27) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) ≠ (3w:word2)`
       by (irule no_host_guard >>
           fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def])) >>
  gvs[encode_def, aes_base_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
  qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
  strip_assume_tac crypto_reg_bound

val NONSECURE_VREG_TAC =
  `((0 >< 0) (asl.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w`
  by (irule crypto_nonsecure_bit >>
      fs[arm64_asl_ok_def, arm64_asl_full_def, arm64_asl_config_def,
         armv9_typesTheory.SCR_EL3_ref_def])

val NORMALIZE_VREG_TAC =
  simp[Num_ABS_31_w2n, vreg_index_cond, listTheory.LENGTH_LUPDATE,
       LUPDATE_LUPDATE_same, combinTheory.I_THM, integer_wordTheory.i2w_pos]

fun crypto_vreg_rewrites asms =
  let
    val length_32 = List.find (can (match_term ``LENGTH zs = 32``)) asms |> valOf |> ASSUME
    val reads = map ASSUME (List.filter is_forall asms)
  in
    combinTheory.I_THM :: MATCH_MP crypto_vreg_index length_32 :: reads
  end

fun NORMALIZE_VREG_INDEX_TAC (goal as (asms, _)) =
  PURE_REWRITE_TAC (crypto_vreg_rewrites asms) goal

val FINISH_VREG_TAC =
  TRY (irule_at (Pos hd) EQ_REFL) >>
  simp_tac bool_ss [crypto_advance_ok, crypto_advance_full] >>
  asm_rewrite_tac [] >>
  irule crypto_advance_rel >>
  asm_rewrite_tac []

val get_vec = EVAL ``functional_storage.get_vec v n``

fun CRYPTO_VALUE_TAC ths =
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    (get_vec :: crypto_write128 :: wordsTheory.w2w_w2w :: wordsTheory.w2w_id ::
     wordsTheory.WORD_ALL_BITS :: wordsTheory.WORD_NOT_0 ::
     wordsTheory.WORD_AND_CLAUSES :: wordsTheory.WORD_OR_CLAUSES ::
     wordsTheory.WORD_XOR_CLAUSES :: ths)

fun memo_crypto_rewrite ths =
  let
    fun rule th =
      let val th = SPEC_ALL th
      in if is_eq (concl th) then th else EQT_INTRO th end
    fun insert (th, net) = Net.insert (lhs (concl th), REWR_CONV th) net
    val net = List.foldl insert Net.empty (map rule (List.concat (map (CONJUNCTS o SPEC_ALL) ths)))
    val memo = ref (Redblackmap.mkDict Term.compare)
    fun normalize t =
      case Redblackmap.peek (!memo, t) of
        SOME th => th
      | NONE =>
          let
            val sub =
              if is_comb t then COMB_CONV normalize t
              else if is_abs t then ABS_CONV normalize t
              else REFL t
            val t' = rhs (concl sub)
            val root = total (CHANGED_CONV (FIRST_CONV (Net.match t' net))) t'
            val th =
              case root of
                NONE => sub
              | SOME rw => TRANS sub (TRANS rw (normalize (rhs (concl rw))))
          in
            memo := Redblackmap.insert (!memo, t, th);
            th
          end
  in
    CONV_TAC normalize
  end

val VREG_VALUE_TAC = CONV_TAC (DEPTH_CONV aslMemLib.VREG_WRITE_CONV)

end
