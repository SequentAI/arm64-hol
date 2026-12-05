structure aslCompleteLoadStoreLib =
struct

open HolKernel boolLib bossLib
open aslCompleteLib aslCompleteCommonTheory aslCompleteLoadStoreDecodeTheory

val unfold_load_store_tac =
  PURE_ONCE_REWRITE_TAC [armv9_p32Theory.DecodeA64_LoadStore_def]

val match_nested_clause = PART_MATCH lhs
  (PURE_REWRITE_RULE [surface_bind] asl_decode_clause_nested)
val unfold_nested_extra =
  RATOR_CONV (RATOR_CONV (RAND_CONV (RAND_CONV (RATOR_CONV (RAND_CONV
    (SIMP_CONV bool_ss [LET_THM]))))))

fun open_load_store_clause tm =
  match_dispatch_clause tm
  handle HOL_ERR _ =>
    let val entry = unfold_nested_extra tm
    in TRANS entry (match_nested_clause (rhs (concl entry))) end

val reduce_load_store_with_tac = reduce_dispatch_tac 24 open_load_store_clause

val reduce_load_store_tac = reduce_load_store_with_tac (K ALL_CONV)

end
