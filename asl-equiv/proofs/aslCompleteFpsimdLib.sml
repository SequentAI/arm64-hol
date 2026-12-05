structure aslCompleteFpsimdLib =
struct

open HolKernel boolLib bossLib aslCompleteLib aslCompleteCommonTheory
open aslCompleteLoadStoreFeaturesLib

val scalar_exclusion = ``(w:word32) && 0x50000000w ≠ 0x10000000w``

fun reduce_fpsimd_domain domain =
  reduce_dispatch_tac 24 match_dispatch_clause (K ALL_CONV) result_set domain

fun reduce_fpsimd mask =
  reduce_fpsimd_domain (mk_conj (mask, scalar_exclusion))

val unfold_fpsimd =
  PURE_ONCE_REWRITE_TAC [armv9_p31Theory.DecodeA64_DataProcFPSIMD_def]

val close_undefined = asm_simp_tac bool_ss
  [sail2_state_monadTheory.throwS_def, pred_setTheory.IN_SING, pairTheory.PAIR_EQ]

fun seal_feature_undefined () =
  let
    val error = ``Error_Undefined ()``
    val propagation = Q.prove (
      `BIGUNION (IMAGE (λp. case p of
          (Value u,s) => {(Ex (Throw ^error),s)} | (Ex e,s) => {(Ex e,s)})
        ((if have then throwS ^error else returnS ()) a)) = throwS ^error a`,
      Cases_on `have` >> simp
        (sail2_state_monadTheory.returnS_def :: exception_simps))
    val monads = [LET_THM, undefined_overrideTheory.undefined_int0_def,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
      sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.throwS_def]
  in
    simp_tac bool_ss
      [LET_THM, undefined_overrideTheory.undefined_int0_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def, pred_setTheory.BIGUNION_INSERT,
       pred_setTheory.BIGUNION_EMPTY, pred_setTheory.IMAGE_INSERT,
       pred_setTheory.IMAGE_EMPTY, pred_setTheory.UNION_EMPTY,
       pairTheory.pair_case_def, pairTheory.UNCURRY, sail2_state_monadTheory.state_result_case_def,
       sail2_state_monadTheory.throwS_def] >>
    PURE_REWRITE_TAC [SIMP_RULE bool_ss monads propagation] >>
    close_undefined
  end

val simplify_rejection = (fn (asms,g) =>
  let val eval = DEPTH_CONV (fn t =>
    if is_eq t andalso null (free_vars t) andalso wordsSyntax.is_word_type (type_of (lhs t))
    then aslEvalLib.EXEC t else raise UNCHANGED)
  in PURE_ONCE_REWRITE_TAC [QCONV eval (result_set g)] (asms,g) end) >>
  simp_tac bool_ss
    ([undefined_overrideTheory.undefined_range0_def,
      undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bitvector0_def, LET_THM,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
      sail2_state_monadTheory.returnS_def] @ exception_simps)


val size = ``(w2w ((w:word32) >>> 22) : word2)``
val flag_positions = [22,23,28,29,30]
val flags = map (fn i => ``word_bit ^(numSyntax.term_of_int i) (w:word32)``) flag_positions

fun bit_mask width = Word.- (Word.<< (0w1, Word.fromInt width), 0w1)

fun fact_bits tm =
  if is_eq tm andalso wordsSyntax.is_word_literal (rhs tm) then
    let val value = Word.fromInt (wordsSyntax.uint_of_word (rhs tm))
    in
      if wordsSyntax.is_word_extract (lhs tm) then
        let val (hi,lo,word,_) = wordsSyntax.dest_word_extract (lhs tm)
            val offset = numSyntax.int_of_term lo
            val shift = Word.fromInt offset
            val width = numSyntax.int_of_term hi - offset + 1
        in SOME (Word.<< (bit_mask width,shift), Word.<< (value,shift)) end
      else if wordsSyntax.is_w2w (lhs tm) andalso wordsSyntax.is_word_lsr (rand (lhs tm)) then
        let val (_,pos) = wordsSyntax.dest_word_lsr (rand (lhs tm))
            val shift = Word.fromInt (numSyntax.int_of_term pos)
            val width = fcpSyntax.dest_int_numeric_type (wordsSyntax.dim_of (lhs tm))
        in SOME (Word.<< (bit_mask width,shift), Word.<< (value,shift)) end
      else if wordsSyntax.is_word_and (lhs tm) then
        let val (_,mask) = wordsSyntax.dest_word_and (lhs tm)
        in if wordsSyntax.is_word_literal mask then
             SOME (Word.fromInt (wordsSyntax.uint_of_word mask), value)
           else NONE
        end
      else NONE
    end
  else if can wordsSyntax.dest_word_bit (if is_neg tm then dest_neg tm else tm) then
    let val (pos,_) = wordsSyntax.dest_word_bit (if is_neg tm then dest_neg tm else tm)
        val mask = Word.<< (0w1, Word.fromInt (numSyntax.int_of_term pos))
    in SOME (mask, if is_neg tm then 0w0 else mask) end
  else NONE

fun fixed_bits facts =
  List.foldl (fn ((m,v),(m',v')) => (Word.orb (m,m'), Word.orb (v,v')))
    (0w0,0w0) (List.mapPartial fact_bits (List.concat (map strip_conj facts)))

fun fixed_word facts field =
  let
    val (_,shift) = wordsSyntax.dest_word_lsr (rand field)
    val offset = Word.fromInt (numSyntax.int_of_term shift)
    val ty = wordsSyntax.dim_of field
    val mask = bit_mask (fcpSyntax.dest_int_numeric_type ty)
    val (known,value) = fixed_bits facts
    val answer = Word.andb (Word.>> (value,offset),mask)
  in
    if Word.andb (Word.>> (known,offset),mask) = mask then
      SOME (word_implies facts
        (mk_eq (field, wordsSyntax.mk_n2w (numSyntax.term_of_int (Word.toInt answer), ty))))
    else NONE
  end

fun known_bits facts =
  let
    val (known,value) = fixed_bits facts
    fun bit_rule bit =
      let val (pos,_) = wordsSyntax.dest_word_bit bit
          val mask = Word.<< (0w1,Word.fromInt (numSyntax.int_of_term pos))
      in
        if Word.andb (known,mask) = 0w0 then NONE
        else
          SOME (if Word.andb (value,mask) = 0w0
                then EQF_INTRO (word_implies facts (mk_neg bit))
                else EQT_INTRO (word_implies facts bit))
      end
  in List.mapPartial bit_rule flags end

fun decode_layout_tac ok_def opcode decode =
  let val slices = slice_word (22,2) :: map condition_bit flag_positions
  in fn (asms,g) =>
  let
    val facts = word_facts asms
    val fixed = valOf (fixed_word facts opcode) :: known_bits facts
    val invalid = hd (List.filter (can (match_term ok_def o dest_neg)) asms)
    val invalid_th = SIMP_RULE (srw_ss()) (fixed @ [DB.fetch "arm64Isa"
      (#Name (dest_thy_const (fst (strip_comb ok_def))) ^ "_def"), LET_THM]) (ASSUME invalid)
    fun reduce_fields (asms,g) =
      let val sized = known_bits (word_facts asms)
      in (asm_simp_tac bool_ss (LET_THM :: slices @ sized @ fixed) >> decode) (asms,g) end
    val known = List.exists (aconv (``word_bit 30 (w:word32)``) o lhs o concl) fixed
    val qcases = if known then ALL_TAC else ASM_CASES_TAC ``word_bit 30 (w:word32)``
    val sizes = case fixed_word facts size of
        SOME th => assume_tac th
      | NONE => wordsLib.Cases_on_word_value `(w2w (w >>> 22) : word2)`
  in
    (if aconv (concl invalid_th) F then CONTR_TAC invalid_th
     else
       assume_tac invalid_th >>
       sizes >> qcases >>
       fs (fixed @ [LET_THM]) >> reduce_fields) (asms,g)
  end end

fun settle_fields facts =
  let
    val (known,value) = fixed_bits facts
    fun project tm =
      let
        val (hi,lo,w,ty) = wordsSyntax.dest_word_extract tm
        val offset = Word.fromInt (numSyntax.int_of_term lo)
        val mask = bit_mask (numSyntax.int_of_term hi - numSyntax.int_of_term lo + 1)
      in
        if aconv w ``w:word32`` andalso Word.andb (Word.>> (known,offset),mask) = mask
        then
          let val field = Word.toInt (Word.andb (Word.>> (value,offset),mask))
          in word_implies facts
               (mk_eq (tm, wordsSyntax.mk_n2w (numSyntax.term_of_int field,ty)))
          end
        else raise UNCHANGED
      end
  in DEPTH_CONV project end

val decoder_eval = computeLib.WEAK_CBV_CONV
  (aslEvalLib.exec_cmp_with [``CheckFPAdvSIMDEnabled64``, ``FPCR_read``] I)


fun reject_with_eval eval (asms,g) =
  let
    val fields = (rewrite_guard THENC SIMP_CONV bool_ss [LET_THM] THENC
      QCONV (settle_fields (word_facts asms))) (result_set g)
    val evaluated = CONV_RULE (RAND_CONV eval) fields
  in
    (PURE_ONCE_REWRITE_TAC [evaluated] >> close_undefined) (asms,g)
  end

val reject_with_exec = reject_with_eval decoder_eval

fun with_msb finish top low =
  let
    val hi = numSyntax.term_of_int top
    val lo = numSyntax.term_of_int low
    val ty = fcpSyntax.mk_int_numeric_type (top - low + 1)
    val extract = inst [alpha |-> ty] ``(^hi >< ^lo) (w:word32) : α word``
    val index = intSyntax.term_of_int (Arbint.fromInt (top - low))
    val test = ``word_bit ^hi (w:word32)``
    val msb = Q.prove (
      `(vec_of_bits [access_vec_dec ^extract ^index] : word1) =
       if ^test then 1w else 0w`,
      simp_tac bool_ss
        [GSYM (EVAL (inst [alpha |-> ty]
          ``(&dimindex(:α) - 1 : int)``)), aslLemmasTheory.vec_of_bits_msb,
         wordsTheory.word_msb_def] >>
      Cases_on `^test` >> asm_rewrite_tac [] >>
      rpt (pop_assum mp_tac) >> blastLib.BBLAST_TAC)
  in fn (asms,g) =>
    let
      val known = word_facts asms
      val fields = (rewrite_guard THENC SIMP_CONV bool_ss [LET_THM] THENC
        QCONV (settle_fields known)) (result_set g)
      val {Thy,Name,...} = dest_thy_const (fst (strip_comb (rhs (concl fields))))
      val bit = word_truth known test
      val reduced = CONV_RULE (RAND_CONV
        (RATOR_CONV (REWR_CONV (DB.fetch Thy (Name ^ "_def"))) THENC
         SIMP_CONV bool_ss [LET_THM, msb, bit] THENC finish)) fields
    in
      (PURE_ONCE_REWRITE_TAC [reduced]) (asms,g)
    end
  end

fun reject_with_msb top low =
  with_msb decoder_eval top low >> close_undefined

fun resolve_word_tests (asms,g) =
  let
    val known = word_facts asms
    val (mask,bits) = fixed_bits known
    fun compared tm =
      case fact_bits tm of
        SOME (field,value) =>
          let val shared = Word.andb (field,mask)
              val differs = Word.andb (value,shared) <> Word.andb (bits,shared)
              val decided = if differs then SOME false else
                if shared = field then SOME true else NONE
              val relevant = List.filter (fn formula =>
                List.exists (fn atom =>
                  case fact_bits atom of
                    SOME (m,_) => Word.andb (m,field) <> 0w0
                  | NONE => false) (strip_conj formula)) known
          in
            case decided of
              SOME true => EQT_INTRO (word_implies relevant tm)
            | SOME false => EQF_INTRO (word_implies relevant (mk_neg tm))
            | NONE => raise UNCHANGED
          end
      | NONE => raise UNCHANGED
    fun guarded tm =
      let val (test,_,_) = dest_cond tm
          val rewrite = case free_vars test of
              [v] => if aconv v ``w:word32`` then compared test else raise UNCHANGED
            | _ => raise UNCHANGED
      in (RATOR_CONV (RATOR_CONV (RAND_CONV (K rewrite))) THENC
          PURE_REWRITE_CONV [COND_CLAUSES]) tm
      end handle HOL_ERR _ => raise UNCHANGED
    val decided = QCONV (TOP_DEPTH_CONV guarded) (result_set g)
  in (PURE_ONCE_REWRITE_TAC [decided] >> close_undefined) (asms,g) end


fun reject_pending pending_defs =
  let
    val expand = PURE_REWRITE_RULE
      (pending_defs @ [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY])
    fun prepare def =
      let
        val input = lhs (concl (SPEC_ALL def))
        val predicate = mk_neg (mk_comb (rator input, ``w:word32``))
        val negated = expand (ASSUME predicate)
        val formula = dest_neg (concl negated)
        fun check_mask eq = Option.map (fn field => (eq,field)) (fact_bits eq)
        val masks = List.mapPartial check_mask
          (find_terms is_eq formula)
      in (predicate,negated,formula,masks) end
    val candidates = map prepare pending_defs
    fun negative_word_equality tm =
      is_neg tm andalso is_eq (dest_neg tm) andalso
      wordsSyntax.is_word_type (type_of (lhs (dest_neg tm))) andalso
      (case free_vars tm of [v] => aconv v ``w:word32`` | _ => false)
    fun contradict facts (known,value) (negated,formula,masks) =
      let
        fun have expression =
          if List.exists (aconv expression) facts then ASSUME expression
          else if is_conj expression then
            let val (a,b) = dest_conj expression in CONJ (have a) (have b) end
          else word_implies facts expression
        fun derive mask expression =
          if aconv mask expression then have mask
          else if is_disj expression then
            let val (left,right) = dest_disj expression
            in if can (find_term (aconv mask)) left
               then DISJ1 (derive mask left) right
               else DISJ2 left (derive mask right)
            end
          else
            let val (left,right) = dest_conj expression
            in if can (find_term (aconv mask)) left
               then CONJ (derive mask left) (have right)
               else CONJ (have left) (derive mask right)
            end
        fun close [] = NONE
          | close ((eq,(mask,pattern)) :: rest) =
              if Word.andb (known,mask) <> mask orelse Word.andb (value,mask) <> pattern
              then close rest
              else
                case total (derive eq) formula of
                  NONE => close rest
                | SOME th => SOME (MP (NOT_ELIM negated) th)
      in close masks end
  in fn (asms,g) =>
    let
      val facts = word_facts asms @ List.filter negative_word_equality asms
      val bits = fixed_bits facts
      val ths = List.mapPartial (fn (predicate,negated,formula,masks) =>
        if List.exists (aconv predicate) asms then contradict facts bits (negated,formula,masks)
        else NONE) candidates
    in
      case ths of th :: _ => CONTR_TAC th (asms,g) | [] => NO_TAC (asms,g)
    end
  end

fun split_fpsimd_bit bit (asms,g) =
      let
        val (known,_) = fixed_bits (word_facts asms)
        val mask = Word.<< (0w1,Word.fromInt bit)
      in
        if Word.andb (known,mask) <> 0w0 then ALL_TAC (asms,g)
        else ASM_CASES_TAC ``word_bit ^(numSyntax.term_of_int bit) (w:word32)`` (asms,g)
      end

fun on_known_bit bit flag tactic (asms,g) =
  let
    val (known,bits) = fixed_bits (word_facts asms)
    val mask = Word.<< (0w1,Word.fromInt bit)
  in
    if Word.andb (known,mask) <> 0w0 andalso (Word.andb (bits,mask) <> 0w0) = flag
    then tactic (asms,g) else ALL_TAC (asms,g)
  end

fun reject_floating_tac pending_defs decode =
  let
    val slices = slice_word (22,2) :: map condition_bit flag_positions
    val excluded = reject_pending pending_defs
    fun reject (asms,g) =
      let val facts = word_facts asms
          val fixed = List.mapPartial I
            [fixed_word facts size] @ known_bits facts
      in
        (simp_tac bool_ss (LET_THM :: slices @ fixed) >> decode) (asms,g)
      end
  in
    excluded ORELSE (split_fpsimd_bit 22 >> split_fpsimd_bit 30 >> (excluded ORELSE reject))
  end

fun feature_rejection feature feature_def =
  reject_unavailable_tac [feature_def]
    (EVAL ``(1w:word1) = 0w`` :: EVAL ``(0w:word1) = 1w`` ::
     absent_feature_simps [feature])

fun reject_fhm_tac () =
  let val bit = condition_bit 30
  in
    simp_tac bool_ss [LET_THM, bit] >>
    ASM_CASES_TAC ``word_bit 30 (w:word32)`` >>
    asm_rewrite_tac [] >>
    feature_rejection ``FEAT_FHM`` armv9_p4Theory.HaveFP16MulNoRoundingToFP32Ext_def
  end

val reject_frint = feature_rejection ``FEAT_FRINTTS`` armv9_p4Theory.HaveFrintExt_def

fun fpsimd_see g = total (dispatch_number o rand o result_set) g

fun on_see low high tac (asms,g) =
  case fpsimd_see g of
    SOME n => if low <= n andalso n <= high then tac (asms,g) else ALL_TAC (asms,g)
  | NONE => ALL_TAC (asms,g)

fun split_fpsimd (asms,g) =
  let val (guard, _, _) = dest_cond (result_set g)
  in
    (ASM_CASES_TAC guard >|
      [PURE_ONCE_REWRITE_TAC [EQT_INTRO (ASSUME guard)] >>
       PURE_ONCE_REWRITE_TAC [COND_CLAUSES],
       pop_assum (fn th => PURE_ONCE_REWRITE_TAC [EQF_INTRO th]) >>
       PURE_ONCE_REWRITE_TAC [COND_CLAUSES]]) (asms,g)
  end

end
