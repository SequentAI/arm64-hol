Theory aslCompleteFpsimdScalar
Ancestors aslCompleteCommon aslCompleteFpsimdScalarPending aslSimScalar arm64Asl
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib

val decoded_sim_if = mk_decoded_sim_if ()

val scalar = ``(w:word32) && 0x50000000w = 0x10000000w``
val reduce_scalar = reduce_fpsimd_domain scalar
val pending = reject_pending [asl_fpsimd_scalar_pending_def]

fun split_fields bits = EVERY (map split_fpsimd_bit bits)

fun scalar_fields bits =
  pending ORELSE (split_fields bits >> (pending ORELSE reject_with_exec))

val scalar_simps = map (CONJUNCT2 o REWRITE_RULE [asl_sim_both_def] o SPEC_ALL)
  [asl_sim_fmov_w_both, aslSimScalarTheory.asl_sim_fmov_x_both,
   aslSimScalarTheory.asl_sim_fmov_to_d_both]

val classify_scalar = classify_with word_facts 4

Triviality transfers_decode:
  w && 0xfffffc00w ∈ {0x1e260000w; 0x9e660000w; 0x9e670000w} ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_scalar >> classify_scalar >> classify_scalar >> classify_scalar >>
  classify_scalar >> classify_scalar >> classify_scalar >> classify_scalar >>
  classify_scalar >> classify_scalar >> classify_scalar >> classify_scalar >>
  classify_scalar >> classify_scalar >> classify_scalar >> classify_scalar >>
  simp_tac bool_ss
    ([decoded_sim_if, optionTheory.option_case_def, encode_def, simd_transfer_base_def,
      reg_fields_def, insert_field_def, optionTheory.SOME_11] @ scalar_simps) >>
  encoding_tac >> simp[]
QED

val supported_transfer =
  CCONTR_TAC >>
  qpat_x_assum `¬∃i. decode _ _ = SOME _ ∧ _` mp_tac >>
  simp_tac bool_ss [] >>
  irule transfers_decode >> asm_rewrite_tac []

val fmov_transfer =
  Cases_on `w && 0xfffffc00w ∈ {0x1e260000w; 0x9e660000w; 0x9e670000w}` >-
    supported_transfer

val reject_transfer_alias = fn (asms,g) =>
  let
    val absent = List.find (can (match_term
      ``(w:word32) && 0xfffffc00w ∉ {0x1e260000w; 0x9e660000w; 0x9e670000w}``)) asms |> valOf
    val expanded = SIMP_CONV bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] (dest_neg absent)
    val admitted = EQ_MP (SYM expanded) (word_implies (word_facts asms) (rhs (concl expanded)))
  in CONTR_TAC (MP (NOT_ELIM (ASSUME absent)) admitted) (asms,g) end


fun on_size sf ft tactic (asms,g) =
  let
    val (known,value) = fixed_bits (word_facts asms)
    val mask = if isSome sf then 0wx80c00000 else 0wx00c00000
    val ty = Word.<< (Word.fromInt ft, 0w22)
    val bits = if sf = SOME true then Word.orb (ty,0wx80000000) else ty
  in
    if Word.andb (known,mask) = mask andalso Word.andb (value,mask) = bits
    then tactic (asms,g) else ALL_TAC (asms,g)
  end

val on_type = on_size NONE
val on_word = on_size (SOME false)
val on_doubleword = on_size (SOME true)
val pending_or_reject = pending ORELSE reject_with_exec
val integer_conversion = pending ORELSE reject_with_exec
val open_fixed = with_msb ALL_CONV 15 10
val reject_open_fixed = simp_tac bool_ss
  ([LET_THM, sail2_concurrency_interfaceTheory.bind_def, aslLemmasTheory.bind_throw,
    armv9_p1Theory.undefined_FPConvOp_def, armv9_p1Theory.undefined_FPRounding_def,
    undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.internal_pick1_def,
    sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def] @
    aslCompleteLoadStoreFeaturesLib.exception_simps)
val conversion = on_see 275 275
val register_transfer = on_see 295 295
val signed_fixed = on_see 336 336
val unsigned_fixed = on_see 337 337
val fp_to_signed = on_see 334 334
val fp_to_unsigned = on_see 335 335
val fixed_point = on_see 334 337

Theorem asl_fpsimd_scalar_rejects:
  w && 0x50000000w = 0x10000000w ∧
  ¬asl_fpsimd_scalar_pending w ∧
  ¬(∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  reduce_scalar >> reduce_scalar >> reduce_scalar >> reduce_scalar >>
  rpt split_fpsimd >>
  close_undefined >>
  conversion (split_fields [22,23,15,16]) >>
  conversion (on_type 0 pending_or_reject) >>
  conversion (on_type 1 pending_or_reject) >>
  conversion (on_type 2 pending_or_reject) >>
  conversion (on_type 3 pending_or_reject) >>
  register_transfer fmov_transfer >>
  register_transfer (split_fields [31,23,22,19,16]) >>
  register_transfer (on_word 0 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_word 1 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_word 2 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_word 3 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_doubleword 0 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_doubleword 1 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_doubleword 2 (reject_transfer_alias ORELSE pending_or_reject)) >>
  register_transfer (on_doubleword 3 (reject_transfer_alias ORELSE pending_or_reject)) >>
  fixed_point (split_fields [22,23,31]) >>
  fixed_point (on_type 2 reject_with_exec) >>
  fixed_point (pending ORELSE split_fpsimd_bit 15) >>
  fp_to_signed (on_type 0 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 0 (pending ORELSE open_fixed)) >>
  fp_to_signed (on_type 1 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 1 (pending ORELSE open_fixed)) >>
  fp_to_signed (on_type 3 (pending ORELSE open_fixed)) >>
  fp_to_unsigned (on_type 3 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 0 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 0 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 1 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 1 (pending ORELSE open_fixed)) >>
  signed_fixed (on_type 3 (pending ORELSE open_fixed)) >>
  unsigned_fixed (on_type 3 (pending ORELSE open_fixed)) >>
  fixed_point reject_open_fixed >>
  on_see 72 72 pending >>
  on_see 211 214 (split_fields [22,23]) >>
  on_see 243 249 (split_fields [22,23]) >>
  on_see 272 274 (split_fields [22,23]) >>
  on_see 284 297 (split_fields [22,23]) >>
  on_see 284 297 (on_type 2 (split_fpsimd_bit 31)) >>
  on_see 344 348 (split_fields [22,23]) >>
  on_see 349 352 (split_fields [22,23]) >>
  on_see 407 411 (split_fields [22,23]) >>
  on_see 456 462 (split_fields [22,23]) >>
  on_see 211 214 pending_or_reject >>
  on_see 243 244 pending_or_reject >>
  on_see 248 249 pending_or_reject >>
  on_see 272 274 pending_or_reject >>
  on_see 284 285 integer_conversion >>
  on_see 286 287 integer_conversion >>
  on_see 288 289 integer_conversion >>
  on_see 290 291 integer_conversion >>
  on_see 292 293 integer_conversion >>
  on_see 294 294 pending >>
  on_see 296 297 integer_conversion >>
  on_see 344 348 pending_or_reject >>
  on_see 349 352 pending_or_reject >>
  on_see 407 411 pending_or_reject >>
  on_see 438 441 pending >>
  on_see 456 459 pending_or_reject >>
  on_see 460 462 pending_or_reject >>
  asm_simp_tac bool_ss []
QED
