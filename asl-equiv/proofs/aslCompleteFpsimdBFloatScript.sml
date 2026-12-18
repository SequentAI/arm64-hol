Theory aslCompleteFpsimdBFloat
Ancestors aslCompleteFpsimdWitness intreal
Libs aslCompleteFpsimdWitnessLib aslEvalLib

open aslCompleteFpsimdWitnessLib

Triviality bfloat_zero_ops:
  BFMulH (0w:word16) 0w a = {(Value (0w:word32),a)} ∧
  FPAdd_BF16 (0w:word32) 0w a = {(Value 0w,a)}
Proof
  conj_tac >> eval_fpsimd >> simplify_fpsimd >> eval_fpsimd >> simplify_fpsimd
QED

val bfdot_cmp = aslEvalLib.exec_cmp_with
  (``armv9_p5$BFMulH`` :: ``armv9_p5$FPAdd_BF16`` :: no_power)
  (floating_extensions o computeLib.add_thms [bfloat_zero_ops])
val eval_bfdot = CONV_TAC (LAND_CONV (computeLib.WEAK_CBV_CONV bfdot_cmp))

Theorem asl_fpsimd_bfdot_zero:
  BFDotAdd (0w:word32) (0w:word16) (0w:word16) (0w:word16) (0w:word16)
    <|FPCRType_bits := 0w|> a = {(Value 0w,a)}
Proof
  eval_bfdot >> simplify_fpsimd >>
  eval_bfdot >> simplify_fpsimd
QED
