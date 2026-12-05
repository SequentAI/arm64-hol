Theory aslCompleteFpsimdReserved
Ancestors aslCompleteCommon aslCompleteFpsimdDecode aslStep arm64Asl
Libs aslCompleteFpsimdLib aslCompleteLib dep_rewrite

open aslCompleteFpsimdLib aslCompleteLib aslStepTheory arm64AslTheory

val reserved =
  ``(w:word32) && 0xbff8fc00w ∈
    {0x2f00fc00w; 0x0f008c00w; 0x0f009c00w; 0x2f009c00w; 0x2f008c00w}``

val retry_no = ``if (w:word32) && 0xbff8fc00w = 0x2f00fc00w then (341:int)
  else if w && 0xbff8fc00w = 0x0f008c00w then 744
  else if w && 0xbff8fc00w = 0x0f009c00w then 920
  else if w && 0xbff8fc00w = 0x2f009c00w then 924 else 928``

val reserved_cases = simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]

fun reduce_retry (asms,g) =
  let val mask = ``(w:word32) && 0xbff8fc00w``
      val pattern = List.find (fn tm => is_eq tm andalso aconv (lhs tm) mask) asms |> valOf
  in reduce_dispatch_tac 6 match_dispatch_clause (K ALL_CONV) result_set pattern (asms,g) end

Theorem reject_reserved_retry:
  ^reserved ∧ SEE_ref.read_from a.regstate = ^retry_no ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  reserved_cases >> strip_tac >>
  qpat_x_assum `SEE_ref.read_from a.regstate = ^retry_no` mp_tac >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  rpt split_fpsimd >>
  close_undefined
QED

Theorem reject_reserved_first_pass:
  ^reserved ∧ ((27 >< 25) w : word3) = 7w ∧ arm64_asl_full a ∧
  branch_decode_progress w res z ∧ seen = ^retry_no ⇒
  res = Ex (Throw (Error_See "asimdimm")) ⇒
  z ≠ a with regstate := (a.regstate with int_reg := a.regstate.int_reg⦇"SEE" ↦ seen⦈)
Proof
  strip_tac >> strip_tac >> strip_tac >>
  `z = a with regstate := SEE_ref.write_to seen a.regstate` by
    (fs[armv9_typesTheory.SEE_ref_def, update_lambda] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC) >>
  `arm64_asl_config z` by metis_tac[full_write_see, arm64_asl_full_def] >>
  `SEE_ref.read_from z.regstate = ^retry_no` by
    fs[armv9_typesTheory.SEE_ref_def, update_lambda, combinTheory.APPLY_UPDATE_THM] >>
  `∃retry post. (retry,post) ∈ ExecuteA64 w z ∧ asl_decode_progress retry` by
    (qpat_x_assum `branch_decode_progress w res z` mp_tac >>
     qpat_assum `res = _` (fn th => PURE_REWRITE_TAC [th, branch_decode_progress_def]) >>
     simp_tac (srw_ss()) [EVAL ``IsSEE (Error_See "asimdimm")``,
       EVAL ``IsExceptionTaken (Error_See "asimdimm")``]) >>
  pop_assum strip_assume_tac >>
  `ExecuteA64 w z =
   DecodeA64_DataProcFPSIMD (w2ui (PC_ref.read_from z.regstate)) w z` by
    (DEP_REWRITE_TAC [asl_execute_decode_config, asl_dispatch_fpsimd] >>
     asm_rewrite_tac []) >>
  qpat_x_assum `(_,_) ∈ ExecuteA64 w z` mp_tac >>
  qpat_assum `ExecuteA64 w z = _` (fn th => PURE_REWRITE_TAC [th]) >>
  strip_tac >>
  rename1 `(retry,post) ∈ DecodeA64_DataProcFPSIMD pc w z` >>
  `(retry,post) ∉ DecodeA64_DataProcFPSIMD pc w z` by
    (irule reject_reserved_retry >> asm_rewrite_tac []) >>
  fs[]
QED
