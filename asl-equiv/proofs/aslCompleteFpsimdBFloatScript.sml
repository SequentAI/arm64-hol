Theory aslCompleteFpsimdBFloat
Ancestors aslCompleteFpsimdWitness intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_bfdot_zero:
  BFDotAdd (0w:word32) (0w:word16) (0w:word16) (0w:word16) (0w:word16)
    <|FPCRType_bits := 0w|> a = {(Value 0w,a)}
Proof
  eval_fpsimd >> simplify_fpsimd >>
  eval_fpsimd >> simplify_fpsimd
QED
