Theory arm64Native
Ancestors arm64IsaCv arm64NativeCaseTable arm64NativeCases
Libs cv_transLib wordsLib arm64NativeCaseLib
val _ = Parse.hide "flags";

Definition nzcv_of_bits_def:
  nzcv_of_bits (f:word4) = (word_bit 3 f, word_bit 2 f, word_bit 1 f, word_bit 0 f)
End

Definition bits_of_nzcv_def:
  bits_of_nzcv (n,z,c,v) : word4 =
    (if n then 8w else 0w) || (if z then 4w else 0w) ||
    (if c then 2w else 0w) || (if v then 1w else 0w)
End

Definition byte_at_def:
  byte_at (w:word32) i = w2w (w >>> (8 * i)) : word8
End

Definition put_many_def:
  put_many base [] tree = tree ∧
  put_many base (value::values) tree =
    put_many (base + 1) values (insert base value tree)
End

Definition read_window_def:
  read_window default 0 base tree = [] ∧
  read_window default (SUC n) base tree =
    lookup_default default tree base :: read_window default n (base + 1) tree
End

(* The observed vector registers start at vbase and wrap from V31 to V0. *)
Definition put_vectors_def:
  put_vectors base [] tree = tree ∧
  put_vectors base (value::values) tree =
    put_vectors ((base + 1) MOD 32) values (insert base value tree)
End

Definition read_vectors_def:
  read_vectors 0 base tree = [] ∧
  read_vectors (SUC n) base tree =
    lookup_default 0w tree base :: read_vectors n ((base + 1) MOD 32) tree
End

Definition test_state_at_def:
  test_state_at vbase w (pc,sp,flags,link,regs,vectors,data) : finite_state =
    let gpr = insert 30 link (put_many 0 regs LN);
        vec = put_vectors vbase vectors LN;
        code = put_many 208 literal_pool (put_many 268 literal_pool
          (put_many 256 [byte_at w 0; byte_at w 1; byte_at w 2; byte_at w 3] LN));
        mem = put_many 4096 data code;
        code_perms = put_many 208 (REPLICATE 48 (perm T F T))
          (put_many 268 (REPLICATE 48 (perm T F T))
            (put_many 256 (REPLICATE 4 (perm T F T)) LN));
        perms = put_many 4096 (REPLICATE 64 (perm T T F)) code_perms
    in arm64_machine gpr sp pc (nzcv_of_bits flags) vec mem perms 0w 0w
End

Definition test_state_def:
  test_state w sample = test_state_at 0 w sample
End

Definition observe_at_def:
  observe_at vbase (s:finite_state) : observation =
    (s.pc, s.sp, bits_of_nzcv s.nzcv, lookup_word 0w s.regs (30w:word5),
     read_window 0w 4 0 s.regs,
     read_vectors 4 vbase s.vregs,
     read_window 0w 64 4096 s.mem)
End

Definition observe_def:
  observe s = observe_at 0 s
End

Definition agrees_with_status_def:
  agrees_with_status vbase fp ((w,instr,before,after) : native_case) ⇔
    decode armv9_4 w = SOME instr ∧ encode instr = SOME w ∧
    (let initial = test_state_at vbase w before;
         input = case fp of NONE => initial
               | SOME (control,status,_) => initial with <| fpcr := control; fpsr := status |>
     in case step_cv armv9_4 input of
       Fault reason => F
     | Next s => observe_at vbase s = after ∧
       case fp of NONE => T
       | SOME (control,_,status) => s.fpcr = control ∧ s.fpsr = status)
End

Definition agrees_at_def:
  agrees_at vbase c ⇔ agrees_with_status vbase NONE c
End

Definition agrees_def:
  agrees c ⇔ agrees_at 0 c
End

val feature = EVAL ``armv9_4``;
val enabled = rhs (concl feature);

val simd_cases =
  map (fn pair => let val (index, base) = pairSyntax.dest_pair pair in
                    (numSyntax.int_of_term index, numSyntax.int_of_term base)
                  end)
    (fst (listSyntax.dest_list (rhs (concl native_simd_cases_def))));

val () = List.app cv_auto_trans [agrees_with_status_def, agrees_at_def];
val () = cv_auto_trans test_state_def;

val fp_inputs = List.foldr
  (fn ((index, status), inputs) => Binarymap.insert (inputs, index, status))
  (Binarymap.mkDict Int.compare) (fp_cases ());

fun check i =
  let
    val name = "native_case_" ^ Int.toString i
    val def = case_def i
    val vbase = case List.find (fn (index, _) => i = index) simd_cases of
                  SOME (_, base) => base
                | NONE => 0
    val base = numSyntax.term_of_int vbase
    val sample = rhs (concl def)
    val verdict = cv_eval (case Binarymap.peek (fp_inputs, i) of
      NONE => ``agrees_at ^base ^sample``
    | SOME status => ``agrees_with_status ^base (SOME ^status) ^sample``)
    val result = EQT_ELIM verdict
      handle HOL_ERR _ => raise Fail (name ^ ": native observation disagrees with step_cv")
  in
    ignore (save_thm (name ^ "_agrees",
      PURE_REWRITE_RULE [GSYM def, GSYM agrees_def] result))
  end;

fun check_fault name feat input reason =
  let
    val prepare = EVAL THENC SIMP_CONV (srw_ss ())
      [arm64IsaTheory.arm64_machine_fn_updates,
       arm64IsaTheory.arm64_machine_accessors] THENC EVAL
    val prepared = prepare input
    val state = rhs (concl prepared)
    val stepped = cv_eval ``step_cv ^feat ^state``
    val expected = ``Fault ^reason : finite_state arm64_result``
    val result = TRANS (AP_TERM ``step_cv ^feat`` prepared) stepped
  in
    if aconv (rhs (concl result)) expected then ignore (save_thm (name, result))
    else raise Fail (name ^ ": expected " ^ term_to_string expected)
  end handle cv_repLib.NeedsTranslation (_, term) =>
    raise Fail (name ^ ": could not evaluate " ^ term_to_string (fst (strip_comb term)));

val initial = ``(256w, 8192w, 0w, 0w, [4096w;4096w], [], REPLICATE 64 0w) : observation``;
val fp_initial = ``(256w, 8192w, 0w, 0w, [],
  [0w;0x3ff0000000000000w;0w], REPLICATE 64 0w) : observation``;
val () = check_fault "fdiv_traps_when_dze_enabled" enabled
  ``test_state 0x1e621820w ^fp_initial with fpcr := 0x200w`` ``FPException``;

val tiny_product = ``(256w, 8192w, 0w, 0w, [],
  [0w;0x0010000000000000w;0x3fe0000000000000w], REPLICATE 64 0w) : observation``;
val () = check_fault "fmul_traps_exact_tiny_when_ufe_enabled" enabled
  ``test_state 0x1e620820w ^tiny_product with fpcr := 0x800w`` ``FPException``;

val afp_agreement = ``λw instr control status source other result.
  agrees_with_status 0 (SOME (control,0w,status))
    (w,instr,
     (256w,8192w,0w,0w,[0w;3w;0w;0w],
      [0x110000000000000000w;source;other;0w],REPLICATE 64 0w),
     (260w,8192w,0w,0w,[0w;3w;0w;0w],
      [result;source;other;0w],REPLICATE 64 0w))``;
val fadd_afp = ``^afp_agreement 0x1e622820w (ScalarFpBinary Fadd 0w 1w 2w)``;
val fneg_afp = ``^afp_agreement 0x1e614020w (ScalarFpUnary Fneg 0w 1w)``;
val fmul_afp = ``^afp_agreement 0x1e620820w (ScalarFpBinary Fmul 0w 1w 2w)``;
val () = app (fn (name, sample) =>
    let
      val statement = rhs (concl (DEPTH_CONV BETA_CONV sample))
      val result = EQT_ELIM (cv_eval statement)
        handle HOL_ERR _ => raise Fail (name ^ ": model case disagrees with step_cv")
    in
      ignore (save_thm (name, result))
    end)
  [("fadd_nep_merges_from_source",
    ``^fadd_afp 4w 0w 0x223ff0000000000000w 0x333ff0000000000000w 0x224000000000000000w``),
   ("fneg_nep_merges_from_destination",
    ``^fneg_afp 4w 0w 0x223ff0000000000000w 0w 0x11bff0000000000000w``),
   ("scvtf_nep_merges_from_destination",
    ``^afp_agreement 0x1e620020w (ScalarFpFromGpr F F 0w 1w)
      4w 0w 0x223ff0000000000000w 0w 0x114008000000000000w``),
   ("fneg_ah_preserves_nan_sign",
    ``^fneg_afp 2w 0w 0x7ff0000000000001w 0w 0x7ff0000000000001w``),
   ("fadd_fiz_flushes_without_idc",
    ``^fadd_afp 1w 0w 1w 0x3ff0000000000000w 0x3ff0000000000000w``),
   ("fadd_legacy_fz_flushes_input_with_idc",
    ``^fadd_afp 0x1000000w 0x80w 1w 0x3ff0000000000000w 0x3ff0000000000000w``),
   ("fadd_ah_fz_keeps_denormal_input",
    ``^fadd_afp 0x1000002w 0x90w 1w 0x3ff0000000000000w 0x3ff0000000000000w``),
   ("fmul_legacy_fz_flushes_tiny_result_with_ufc",
    ``^fmul_afp 0x1000000w 8w 0x0010000000000000w 0x3fe0000000000000w 0w``),
   ("fmul_ah_fz_flushes_tiny_result_with_ufc_and_ixc",
    ``^fmul_afp 0x1000002w 0x18w 0x0010000000000000w 0x3fe0000000000000w 0w``)];

val store_state = ``test_state 0xad000400w ^initial``;
val load_state = ``test_state 0xad400420w ^initial``;
val () = check_fault "store_rejects_read_only_last_byte" enabled
  ``^store_state with perms := insert 4127 (perm T F F) (^store_state).perms`` ``Store``;
val () = check_fault "store_rejects_executable_last_byte" enabled
  ``^store_state with perms := insert 4127 (perm T T T) (^store_state).perms`` ``Store``;
val () = check_fault "load_rejects_unreadable_last_byte" enabled
  ``^load_state with perms := insert 4127 (perm F F F) (^load_state).perms`` ``Load``;
val () = check_fault "fetch_rejects_writable_code" enabled
  ``^store_state with perms := insert 259 (perm T T T) (^store_state).perms`` ``Fetch``;
val () = check_fault "fetch_rejects_misaligned_pc" enabled
  ``^store_state with pc := 257w`` ``PCAlignment``;
val () = check_fault "sp_load_rejects_misaligned_base" enabled
  ``test_state 0x384017e1w ^initial with sp := 4097w`` ``SPAlignment``;
val () = check_fault "q_store_requires_asimd" ``^enabled with asimd := F`` store_state ``Unsupported``;
val () = check_fault "crc_requires_crc32" ``^enabled with crc32 := F``
  ``test_state 0x9ac15c00w ^initial`` ``Unsupported``;
val () = check_fault "crc_rejects_wrong_sf" enabled
  ``test_state 0x1ac15c00w ^initial`` ``Unsupported``;
val () = app (fn (name, word) =>
    check_fault name ``^enabled with cssc := F`` ``test_state ^word ^initial`` ``Unsupported``)
  [("cssc_abs_requires_cssc", ``0xdac02020w : word32``),
   ("cssc_cnt_requires_cssc", ``0xdac01c20w : word32``),
   ("cssc_ctz_requires_cssc", ``0xdac01820w : word32``),
   ("cssc_smax_imm_requires_cssc", ``0x11c00420w : word32``),
   ("cssc_umin_reg_requires_cssc", ``0x9ac26c20w : word32``)];
val () = check_fault "pmull_requires_pmull" ``^enabled with pmull := F``
  ``test_state 0x4ee1e000w ^initial`` ``Unsupported``;
val () = check_fault "pmull_rejects_reserved_4s_form" enabled
  ``test_state 0x0ea1e000w ^initial`` ``Unsupported``;
val () = check_fault "aese_requires_aes" ``^enabled with aes := F``
  ``test_state 0x4e284820w ^initial`` ``Unsupported``;
val () = check_fault "aese_requires_asimd" ``^enabled with asimd := F``
  ``test_state 0x4e284820w ^initial`` ``Unsupported``;
val () = check_fault "unknown_word_is_unsupported" enabled
  ``test_state 0w ^initial`` ``Unsupported``;
val () = check_fault "ccmp_rejects_bit4" enabled
  ``test_state 0xfa498812w ^initial`` ``Unsupported``;
val () = check_fault "and_imm_rejects_reserved_mask" enabled
  ``test_state 0x1200fc00w ^initial`` ``Unsupported``;
val () = check_fault "post_index_load_rejects_base_destination_overlap" enabled
  ``test_state 0x38401442w ^initial`` ``Unsupported``;
val () = check_fault "q_load_rejects_destination_overlap" enabled
  ``test_state 0xad400020w ^initial`` ``Unsupported``;

(* Single-register post-index transfers must check the last byte before writeback. *)
val single_store = ``test_state 0xb8004401w ^initial``;
val single_load = ``test_state 0xf8408401w ^initial``;
val () = check_fault "single_store_rejects_executable_last_byte" enabled
  ``^single_store with perms := insert 4099 (perm T T T) (^single_store).perms`` ``Store``;
val () = check_fault "single_load_rejects_unreadable_last_byte" enabled
  ``^single_load with perms := insert 4103 (perm F F F) (^single_load).perms`` ``Load``;

val pair_store = ``test_state 0xa8810801w ^initial``;
val () = check_fault "scalar_pair_rejects_executable_last_byte" enabled
  ``^pair_store with perms := insert 4111 (perm T T T) (^pair_store).perms`` ``Store``;
val () = check_fault "scalar_pair_rejects_unreadable_last_byte" enabled
  ``test_state 0xa8c10801w ^initial with
    perms := insert 4111 (perm F F F) (^pair_store).perms`` ``Load``;
val () = check_fault "scalar_preindex_sp_checks_base" enabled
  ``test_state 0xa9bf8be1w ^initial with sp := 4104w`` ``SPAlignment``;
val () = check_fault "pair_writeback_rejects_base_overlap" enabled
  ``test_state 0xa8810800w ^initial`` ``Unsupported``;
val () = check_fault "pair_writeback_rejects_second_register_overlap" enabled
  ``test_state 0xa8810001w ^initial`` ``Unsupported``;
val () = check_fault "scalar_pair_load_rejects_duplicate_destination" enabled
  ``test_state 0xa9400401w ^initial`` ``Unsupported``;
val () = check_fault "w_bitfield_rejects_oversize_rotation" enabled
  ``test_state 0x53207c20w ^initial`` ``Unsupported``;

val q_post_load = ``test_state 0x3cc10420w ^initial``;
val () = check_fault "q_post_load_rejects_unreadable_last_byte" enabled
  ``^q_post_load with perms := insert 4111 (perm F F F) (^q_post_load).perms`` ``Load``;
val () = check_fault "q_post_load_checks_sp_before_access" enabled
  ``test_state 0x3cc107e0w ^initial with sp := 4097w`` ``SPAlignment``;
val () = check_fault "q_pair_store_checks_sp_before_access" enabled
  ``test_state 0xad0003e0w ^initial with sp := 4097w`` ``SPAlignment``;
val () = check_fault "simd_unprivileged_load_is_unallocated" enabled
  ``test_state 0x3cc10820w ^initial`` ``Unsupported``;
val () = check_fault "addv_64bit_arrangement_is_unsupported" enabled
  ``test_state 0x4ef1b800w ^initial`` ``Unsupported``;
(* Match the RET on the read-only page used by the hardware test. *)
val page_store = ``test_state 0xf9000001w ^initial``;
val read_only_page =
  ``^page_store with
    <| mem := put_many 4096 (GENLIST (byte_at 0xd65f03c0w) 4) (^page_store).mem;
       perms := put_many 4096 (REPLICATE 64 (perm T F F)) (^page_store).perms |>``;
val () = check_fault "read_only_page_denies_store" enabled read_only_page ``Store``;
val () = check_fault "read_only_page_denies_fetch" enabled
  ``^read_only_page with pc := 4096w`` ``Fetch``;
val () = check_fault "cnt_rejects_reserved_size" enabled
  ``test_state 0x0e605800w ^initial`` ``Unsupported``;
val () = check_fault "tbl_reserved_op2_is_unsupported" enabled
  ``test_state 0x4e412000w ^initial`` ``Unsupported``;
val () = check_fault "ext_q0_reserved_imm_is_unsupported" enabled
  ``test_state 0x2e014000w ^initial`` ``Unsupported``;
val () = check_fault "simd_copy_rejects_zero_imm5" enabled
  ``test_state 0x0e0007bcw ^initial`` ``Unsupported``;
val () = check_fault "simd_permute_rejects_q0_64bit" enabled
  ``test_state 0x0ede1bbcw ^initial`` ``Unsupported``;
val () = check_fault "rev32_rejects_reserved_size" enabled
  ``test_state 0x6ea00800w ^initial`` ``Unsupported``;
val q_store = ``test_state 0x3d800020w ^initial``;
val () = check_fault "q_store_rejects_unwritable_last_byte" enabled
  ``^q_store with perms := insert 4111 (perm T F F) (^q_store).perms`` ``Store``;
val () = check_fault "q_store_checks_sp_before_access" enabled
  ``test_state 0x3d8003e0w ^initial with sp := 4097w`` ``SPAlignment``;
(* Structure transfers check every byte and SP alignment before any access. *)
val multi_load = ``test_state 0x4c40a000w ^initial``;
val () = check_fault "multi_load_rejects_unreadable_last_byte" enabled
  ``^multi_load with perms := insert 4127 (perm F F F) (^multi_load).perms`` ``Load``;
val multi_store = ``test_state 0x4c00a000w ^initial``;
val () = check_fault "multi_store_rejects_unwritable_last_byte" enabled
  ``^multi_store with perms := insert 4127 (perm T F F) (^multi_store).perms`` ``Store``;
val lane_load = ``test_state 0x4d60a400w ^initial``;
val () = check_fault "lane_load_rejects_unreadable_last_byte" enabled
  ``^lane_load with perms := insert 4127 (perm F F F) (^lane_load).perms`` ``Load``;
val lane_store = ``test_state 0x0d20b000w ^initial``;
val () = check_fault "lane_store_rejects_unwritable_last_byte" enabled
  ``^lane_store with perms := insert 4111 (perm T F F) (^lane_store).perms`` ``Store``;
(* The first byte is also inaccessible, so a permission check made first
   would report Load or Store. *)
val sp_multi_load = ``test_state 0x4c4073e0w ^initial with sp := 4097w``;
val () = check_fault "multi_load_checks_sp_before_access" enabled
  ``^sp_multi_load with perms := insert 4097 (perm F F F) (^sp_multi_load).perms``
  ``SPAlignment``;
val sp_lane_store = ``test_state 0x0d0003e0w ^initial with sp := 4097w``;
val () = check_fault "lane_store_checks_sp_before_access" enabled
  ``^sp_lane_store with perms := insert 4097 (perm T F F) (^sp_lane_store).perms``
  ``SPAlignment``;

(* Each crypto instruction needs its own feature. *)
val () = app (fn (name, feat, word) =>
    check_fault (name ^ "_requires_its_feature") feat
      ``test_state ^word ^initial`` ``Unsupported``)
  [("sha1c", ``^enabled with sha1 := F``, ``0x5e020020w : word32``),
   ("sha1p", ``^enabled with sha1 := F``, ``0x5e021020w : word32``),
   ("sha1m", ``^enabled with sha1 := F``, ``0x5e022020w : word32``),
   ("sha1su0", ``^enabled with sha1 := F``, ``0x5e023020w : word32``),
   ("sha1h", ``^enabled with sha1 := F``, ``0x5e280820w : word32``),
   ("sha1su1", ``^enabled with sha1 := F``, ``0x5e281820w : word32``),
   ("sha256h", ``^enabled with sha256 := F``, ``0x5e024020w : word32``),
   ("sha256h2", ``^enabled with sha256 := F``, ``0x5e025020w : word32``),
   ("sha256su1", ``^enabled with sha256 := F``, ``0x5e026020w : word32``),
   ("sha256su0", ``^enabled with sha256 := F``, ``0x5e282820w : word32``),
   ("sha512h", ``^enabled with sha512 := F``, ``0xce628020w : word32``),
   ("sha512h2", ``^enabled with sha512 := F``, ``0xce628420w : word32``),
   ("sha512su1", ``^enabled with sha512 := F``, ``0xce628820w : word32``),
   ("sha512su0", ``^enabled with sha512 := F``, ``0xcec08020w : word32``),
   ("rax1", ``^enabled with sha3 := F``, ``0xce628c20w : word32``),
   ("eor3", ``^enabled with sha3 := F``, ``0xce020c20w : word32``),
   ("bcax", ``^enabled with sha3 := F``, ``0xce220c20w : word32``),
   ("xar", ``^enabled with sha3 := F``, ``0xce820c20w : word32``),
   ("sm3partw1", ``^enabled with sm3 := F``, ``0xce62c020w : word32``),
   ("sm3partw2", ``^enabled with sm3 := F``, ``0xce62c420w : word32``),
   ("sm3ss1", ``^enabled with sm3 := F``, ``0xce420c20w : word32``),
   ("sm3tt1a", ``^enabled with sm3 := F``, ``0xce429020w : word32``),
   ("sm3tt1b", ``^enabled with sm3 := F``, ``0xce429420w : word32``),
   ("sm3tt2a", ``^enabled with sm3 := F``, ``0xce429820w : word32``),
   ("sm3tt2b", ``^enabled with sm3 := F``, ``0xce429c20w : word32``),
   ("sm4ekey", ``^enabled with sm4 := F``, ``0xce62c820w : word32``),
   ("sm4e", ``^enabled with sm4 := F``, ``0xcec08420w : word32``)];
val () = app (fn (name, feat, word) =>
    check_fault (name ^ "_requires_its_feature") feat
      ``test_state ^word ^initial`` ``Unsupported``)
  [("sdot_vec", ``^enabled with dotprod := F``, ``0x4e9e97bcw : word32``),
   ("udot_vec", ``^enabled with dotprod := F``, ``0x6e9e97bcw : word32``),
   ("sdot_elt", ``^enabled with dotprod := F``, ``0x4f9eebbcw : word32``),
   ("udot_elt", ``^enabled with dotprod := F``, ``0x6f9eebbcw : word32``),
   ("usdot_vec", ``^enabled with i8mm := F``, ``0x4e9e9fbcw : word32``),
   ("sudot_elt", ``^enabled with i8mm := F``, ``0x4f1efbbcw : word32``),
   ("usdot_elt", ``^enabled with i8mm := F``, ``0x4f9efbbcw : word32``),
   ("smmla", ``^enabled with i8mm := F``, ``0x4e9ea7bcw : word32``),
   ("ummla", ``^enabled with i8mm := F``, ``0x6e9ea7bcw : word32``),
   ("usmmla", ``^enabled with i8mm := F``, ``0x4e9eafbcw : word32``),
   ("sqrdmlah_vec", ``^enabled with rdm := F``, ``0x6e5e87bcw : word32``),
   ("sqrdmlsh_vec", ``^enabled with rdm := F``, ``0x6e5e8fbcw : word32``),
   ("sqrdmlah_elt", ``^enabled with rdm := F``, ``0x6f5ed9acw : word32``),
   ("sqrdmlsh_elt", ``^enabled with rdm := F``, ``0x6f5ef9acw : word32``),
   ("sqrdmlah_scalar", ``^enabled with rdm := F``, ``0x7e5e87bcw : word32``),
   ("sqrdmlsh_scalar", ``^enabled with rdm := F``, ``0x7e5e8fbcw : word32``),
   ("sqrdmlah_scalar_elt", ``^enabled with rdm := F``, ``0x7f5ed9acw : word32``),
   ("sqrdmlsh_scalar_elt", ``^enabled with rdm := F``, ``0x7f5ef9acw : word32``)];
val () = check_fault "umulh_rejects_reserved_accumulator" enabled
  ``test_state 0x9bc07800w ^initial`` ``Unsupported``;
val no_asimd = EVAL ``^enabled with asimd := F``;
val () = app (fn (index, _) =>
  let
    val name = "native_case_" ^ Int.toString index
    val sample = rhs (concl (case_def index))
    val (word, _) = pairSyntax.dest_pair sample
    val state = ``test_state ^word ^initial``
    val result = TRANS (AP_THM (AP_TERM ``step_cv`` no_asimd) state)
      (cv_eval ``step_cv ^(rhs (concl no_asimd)) ^state``)
  in
    if aconv (rhs (concl result)) ``Fault Unsupported : finite_state arm64_result``
    then ignore (save_thm (name ^ "_requires_asimd", result))
    else raise Fail (name ^ "_requires_asimd: expected Fault Unsupported")
  end) simd_cases;

val count = numSyntax.int_of_term (rhs (concl native_case_count_def));
val () = List.app check (List.tabulate (count, I));
