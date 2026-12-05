structure aslCompleteLoadStoreFeaturesLib =
struct

open HolKernel boolLib bossLib aslCompleteLoadStoreFeaturesTheory

val result_set = snd o pred_setSyntax.dest_in o dest_neg

fun absent_feature_simps features =
  map (fn f => EVAL ``access_list_dec (features_of asl_profile_v94) (num_of_Feature ^f)``)
    features

val exception_simps =
  [pairTheory.PAIR_EQ, pairTheory.pair_case_def, pairTheory.UNCURRY,
   sail2_state_monadTheory.state_result_case_def, sail2_state_monadTheory.throwS_def,
   pred_setTheory.IN_SING, pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.UNION_EMPTY]

fun reject_unavailable_tac feature_defs feature_simps (asms,g) =
  let val call = result_set g
      val {Thy,Name,...} = dest_thy_const (fst (strip_comb call))
      val def = DB.fetch Thy (Name ^ "_def")
      val preservation = PART_MATCH (rand o snd o dest_imp)
                           aslCompleteCommonTheory.full_write_see (rand call)
  in
    (drule_then assume_tac preservation >>
     asm_simp_tac bool_ss
       (def :: asl_load_store_feature_read :: feature_defs @ feature_simps @
         [LET_THM, sail2_concurrency_interfaceTheory.bind_def,
          sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
          sail2_monadic_combinatorsTheory.or_boolM_def,
          sail2_monadic_combinatorsTheory.and_boolM_def] @
         exception_simps)) (asms,g)
  end

end
