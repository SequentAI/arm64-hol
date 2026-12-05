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

fun reject_with_exec (asms,g) =
  let
    val fields = (rewrite_guard THENC QCONV (settle_fields (word_facts asms))) (result_set g)
    val evaluated = CONV_RULE (RAND_CONV aslEvalLib.EXEC) fields
  in
    (PURE_ONCE_REWRITE_TAC [evaluated] >> close_undefined) (asms,g)
  end

fun reject_with_msb top low =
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
         SIMP_CONV bool_ss [LET_THM, msb, bit] THENC
         aslEvalLib.EXEC)) fields
    in
      (PURE_ONCE_REWRITE_TAC [reduced] >> close_undefined) (asms,g)
    end
  end

fun reject_pending pending_defs =
  let
    val expand = PURE_REWRITE_RULE
      (pending_defs @ [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY])
  in fn (asms,g) =>
      let
        val facts = word_facts asms
        val predicates = List.filter (fn tm =>
          is_neg tm andalso List.exists (fn d =>
            can (match_term (lhs (concl (SPEC_ALL d)))) (dest_neg tm)) pending_defs) asms
        val (known,value) = fixed_bits facts
        fun proved_mask eq =
          case fact_bits eq of
            SOME (mask,pattern) => Word.andb (known,mask) = mask andalso
              Word.andb (value,mask) = pattern
          | NONE => false
        fun contradict pred =
          let
            val negated = expand (ASSUME pred)
            val masks = find_terms proved_mask (concl negated)
          in
            if null masks then NONE
            else
              let
                val checked = map (word_implies facts) masks
                val th = SIMP_RULE bool_ss checked negated
              in
                if aconv (concl th) F then SOME th
                else
                  Option.map (fn good => MP (NOT_ELIM th) good)
                    (total (word_implies facts o dest_neg) (concl th))
              end
          end
      in
        case List.mapPartial contradict predicates of
          th :: _ => CONTR_TAC th (asms,g)
        | [] => NO_TAC (asms,g)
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

fun on_see low high tac (asms,g) =
  case total dispatch_number (result_set g) of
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
