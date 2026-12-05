Theory aslCompleteLoadStoreUnallocated
Ancestors aslCompleteLoadStoreDecode aslCompleteLoadStoreFeatures
Libs aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib wordsLib

open aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib

val reduce_unallocated_tac = reduce_load_store_tac result_set
  ``(w:word32) && 0xbe000000w = 0x8c000000w``

Theorem asl_load_store_structure_reserved:
  w && 0xbe000000w = 0x8c000000w ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >>
  reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >>
  reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >> reduce_unallocated_tac >>
  reduce_unallocated_tac >>
  asm_simp_tac bool_ss exception_simps
QED
