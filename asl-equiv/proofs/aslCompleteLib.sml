structure aslCompleteLib =
struct

open HolKernel boolLib bossLib
open armv9_p32Theory arm64IsaTheory

val dispatch_slice_simps = [sail2_operators_mwordsTheory.subrange_vec_dec_def,
  sail2_valuesTheory.nat_of_int_def, combinTheory.I_THM,
  integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT]

(* Split one Sail dispatch test, keeping the selected sub-decoder intact. *)
fun dispatch_once (asms, g) =
  let val tm = find_term (fn tm => is_cond tm andalso
        can (match_term ``f (a with regstate := SEE_ref.write_to k a.regstate)``)
            (#2 (boolSyntax.dest_cond tm))) g
      val (guard, _, _) = boolSyntax.dest_cond tm
  in (ASM_CASES_TAC guard >> asm_rewrite_tac []) (asms, g) end

(* Use only encoding tests as hypotheses of the bit-vector proof. *)
fun word_facts asms =
  List.filter (fn tm => (not (is_neg tm) orelse
    aconv (fst (strip_comb (dest_neg tm))) ``word_bit : num -> word32 -> bool``) andalso
    (case free_vars tm of [v] => aconv v ``w:word32`` | _ => false)) asms

fun word_implies facts tm =
  let val prove = EQT_ELIM o blastLib.BBLAST_CONV
  in if null facts then prove tm
     else MP (prove (mk_imp (list_mk_conj facts, tm)))
             (LIST_CONJ (map ASSUME facts))
  end

fun word_truth facts tm =
  let val th = QCONV (PURE_REWRITE_CONV [COND_RAND, COND_RATOR]) tm
      val reduced = rhs (concl th)
      val decided = EQF_INTRO (word_implies facts (mk_neg reduced))
        handle HOL_ERR _ => EQT_INTRO (word_implies facts reduced)
  in TRANS th decided end

fun classify_with facts_of maximum (asms, g) =
  case total (find_term (can (match_term
        ``option$option_CASE (if c then x else y : arm64_instr option) z k``))) g of
    NONE => ALL_TAC (asms,g)
  | SOME opt_case =>
      let val tm = hd (snd (strip_comb opt_case))
          val facts = facts_of asms
          fun pick remaining tm =
            if remaining = 0 orelse not (is_cond tm) then REFL tm else
            (let val (guard, _, no) = boolSyntax.dest_cond tm
                 val th = word_truth facts guard
                 val selected = (RATOR_CONV (RATOR_CONV (RAND_CONV (K th))) THENC
                                 PURE_ONCE_REWRITE_CONV [COND_CLAUSES]) tm
             in if aconv (rhs (concl th)) ``T`` then selected
                else TRANS selected (pick (remaining - 1) no)
             end handle HOL_ERR _ => REFL tm)
      in PURE_ONCE_REWRITE_TAC [pick maximum tm] (asms,g) end

val slice_simps = [sail2_operators_mwordsTheory.slice_def,
  sail2_operators_mwordsTheory.subrange_vec_dec_def,
  sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]

fun slice_word (offset, width) =
  let val pos = numSyntax.term_of_int offset
      val off = intSyntax.term_of_int (Arbint.fromInt offset)
      val size = intSyntax.term_of_int (Arbint.fromInt width)
      val ty = wordsSyntax.mk_int_word_type width
      val input = inst [beta |-> wordsSyntax.dest_word_type ty]
                    ``slice (w:word32) ^off ^size : β word``
      val output = wordsSyntax.mk_w2w (``(w:word32) >>> ^pos``, wordsSyntax.dest_word_type ty)
  in Q.prove (`^input = ^output`,
       simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss) slice_simps >>
       blastLib.BBLAST_TAC)
  end

fun condition_bit n =
  let val pos = numSyntax.term_of_int n
      val off = intSyntax.term_of_int (Arbint.fromInt n)
  in Q.prove (`(slice (w:word32) ^off 1 : word1) =
                if word_bit ^pos w then 1w else 0w`,
       simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss) slice_simps >>
       Cases_on `word_bit ^pos w` >> asm_rewrite_tac [] >>
       pop_assum mp_tac >> blastLib.BBLAST_TAC)
  end

(* Resolve only the active decoder guard at each step. *)
fun resolve_see_tests (asms,g) =
  let
    val outcome = lhs g
    val facts = word_facts asms
    fun loop 0 t = REFL t
      | loop n t =
          if not (is_cond t) then REFL t
          else
            let
              val (guard, _, _) = boolSyntax.dest_cond t
              val truth = word_truth facts guard
              val step = (RATOR_CONV (RATOR_CONV (RAND_CONV (K truth))) THENC
                          PURE_ONCE_REWRITE_CONV [COND_CLAUSES]) t
            in TRANS step (loop (n - 1) (rhs (concl step))) end
  in PURE_ONCE_REWRITE_TAC [loop 8 outcome] (asms,g) end

fun dispatch_number g =
  let val write = find_term
        (can (match_term ``SEE_ref.write_to see rs``)) g
  in intSyntax.int_of_term (rand (rator write)) |> Arbint.toInt end

val classification = SIMP_CONV (srw_ss())
  [classify_def, armv9_4_def, LET_THM, bit_op_base_def, cssc_unary_base_def]
  ``classify armv9_4 (w:word32)``

val fpsimd_classification =
  CONV_RULE (RAND_CONV (SIMP_CONV (srw_ss())
    [classify_simd_def, armv9_4_def, LET_THM, simd_transfer_base_def,
     aes_base_def, fp_unary_base_def, fp_binary_base_def])) classification

fun mk_decoded_sim_if () = Q.prove (
  `(∃j. (if ok then SOME i else NONE) = SOME j ∧ asl_sim_full j) ⇔
   ok ∧ asl_sim_full i`,
  Cases_on `ok` >> simp[])

(* Expose Boolean tests to the bit prover without expanding each flag into
   a conditional word. *)
val flag_bits_at = map (fn n =>
  let val bit = numSyntax.term_of_int n
  in Q.prove (`flag_field (word_bit ^bit w) ^bit =
                (w:word32) && (1w << ^bit)`,
       Cases_on `word_bit ^bit w` >> simp[flag_field_def] >>
       pop_assum mp_tac >> blastLib.BBLAST_TAC)
  end)

fun encoding_tac (asms, g) =
  let val facts = word_facts asms
      val tm = find_term (fn tm => is_eq tm andalso aconv (rhs tm) ``w:word32``) g
      val th = EQT_INTRO (word_implies facts tm)
        handle HOL_ERR _ => word_truth facts tm
  in PURE_ONCE_REWRITE_TAC [th] (asms, g) end

open aslCompleteCommonTheory

val int_ss = bool_ss ++ intSimps.INT_REDUCE_ss

val surface_bind = GSYM (SIMP_RULE bool_ss [LET_THM, ETA_THM]
  sail2_concurrency_interfaceTheory.bind_def)
val match_dispatch_clause = PART_MATCH lhs
  (PURE_REWRITE_RULE [surface_bind] asl_decode_clause_at_see)
val rewrite_guard = SIMP_CONV int_ss
  (sail2_operators_mwordsTheory.slice_def :: dispatch_slice_simps)
val bind_head = ``sail2_concurrency_interface$bind``
val read_see = ``SEE_ref.read_from a.regstate = (seen:int)``

(* Walk the right spine without simplifying the instruction bodies.
   Keep the surviving guards in their original decoder order. *)
fun reduce_dispatch_tac limit open_clause refine_guard outcome subgroup (asms,g) =
  let
    fun require field =
      case List.find (aconv field) asms of
        SOME th => th
      | NONE => raise Fail ("Missing subgroup hypothesis: " ^ term_to_string field)
    val known = map require (strip_conj subgroup)
    val see = ASSUME (List.find (can (match_term read_see)) asms |> valOf)
    val guard_conv = RATOR_CONV o RATOR_CONV o RAND_CONV
    fun reduce 0 tm = REFL tm
      | reduce n tm =
      if is_cond tm then
        MK_COMB (REFL (rator tm), reduce n (rand tm))
      else if not (same_const (fst (strip_comb tm)) bind_head)
      then REFL tm
      else
        let
          val unfolded = open_clause tm
          val conditional = rhs (concl unfolded)
          val guard = #1 (boolSyntax.dest_cond conditional)
          val canonical = (SIMP_CONV int_ss [see] THENC rewrite_guard THENC
                           refine_guard conditional) guard
          val proof = total (word_implies known) (mk_neg (rhs (concl canonical)))
          val transformed =
            case proof of
              SOME negated =>
                (guard_conv (K (TRANS canonical (EQF_INTRO negated))) THENC
                 REWR_CONV (CONJUNCT2 (SPEC_ALL COND_CLAUSES))) conditional
            | NONE => guard_conv (K canonical) conditional
        in
          TRANS (TRANS unfolded transformed) (reduce (n - 1) (rhs (concl transformed)))
        end
  in PURE_ONCE_REWRITE_TAC [reduce limit (outcome g)] (asms,g) end

end
