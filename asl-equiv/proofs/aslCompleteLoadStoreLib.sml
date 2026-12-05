structure aslCompleteLoadStoreLib =
struct

open HolKernel boolLib bossLib
open aslCompleteLib aslCompleteCommonTheory aslCompleteLoadStoreDecodeTheory

val int_ss = bool_ss ++ intSimps.INT_REDUCE_ss

val unfold_load_store_tac =
  PURE_ONCE_REWRITE_TAC [armv9_p32Theory.DecodeA64_LoadStore_def]

val surface_bind = GSYM (SIMP_RULE bool_ss [LET_THM, ETA_THM]
  sail2_concurrency_interfaceTheory.bind_def)
val match_clause = PART_MATCH lhs
  (PURE_REWRITE_RULE [surface_bind] asl_decode_clause_at_see)
val match_nested_clause = PART_MATCH lhs
  (PURE_REWRITE_RULE [surface_bind] asl_decode_clause_nested)
val unfold_nested_extra =
  RATOR_CONV (RATOR_CONV (RAND_CONV (RAND_CONV (RATOR_CONV (RAND_CONV
    (SIMP_CONV bool_ss [LET_THM]))))))
val rewrite_guard = SIMP_CONV int_ss
  (sail2_operators_mwordsTheory.slice_def :: dispatch_slice_simps)
val bind_head = ``sail2_concurrency_interface$bind``
val read_see = ``SEE_ref.read_from a.regstate = (seen:int)``

(* Walk the right spine without simplifying the instruction bodies.
   Keep the surviving guards in their original decoder order. *)
fun reduce_load_store_with_tac refine_guard outcome subgroup (asms,g) =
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
          val (entry,clause) = (REFL tm, match_clause tm)
            handle HOL_ERR _ =>
              let val entry = unfold_nested_extra tm
              in (entry, match_nested_clause (rhs (concl entry))) end
          val unfolded = TRANS entry clause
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
  in PURE_ONCE_REWRITE_TAC [reduce 24 (outcome g)] (asms,g) end

val reduce_load_store_tac = reduce_load_store_with_tac (K ALL_CONV)

end
