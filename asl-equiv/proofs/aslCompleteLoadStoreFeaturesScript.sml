Theory aslCompleteLoadStoreFeatures
Ancestors aslCompleteCommon
Libs aslEvalLib

Theorem asl_load_store_feature_read:
  arm64_asl_full a ⇒
  IsFeatureImplemented feature a =
    {(Value (access_list_dec (features_of asl_profile_v94) (num_of_Feature feature)),a)}
Proof
  strip_tac >>
  `FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94` by
    fs[arm64_asl_full_def] >>
  asm_simp_tac (srw_ss()) [armv9_p1Theory.IsFeatureImplemented_def,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
    sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
    sail2_state_monadTheory.returnS_def]
QED
