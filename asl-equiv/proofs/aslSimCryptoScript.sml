Theory aslSimCrypto
Ancestors aslStep arm64Isa aslSimCryptoAes aslSimCryptoSha aslSimCryptoSm
          aslSimCryptoVector aslSimCryptoExt

Definition asl_crypto_instr_def:
  asl_crypto_instr i ⇔
    case i of
      Aes _ _ _ => T
    | ShaThree _ _ _ _ => T
    | ShaTwo _ _ _ => T
    | CryptoFour _ _ _ _ _ => T
    | Sm3Tt _ _ _ _ _ => T
    | CryptoThree _ _ _ _ _ => T
    | Xar _ _ _ _ => T
    | CryptoTwo _ _ _ => T
    | _ => F
End

Theorem asl_crypto_sim_both:
  asl_crypto_instr i ⇒ asl_sim_both i
Proof
  Cases_on `i` >>
  simp[asl_crypto_instr_def, asl_sim_aes, asl_sim_sha_three, asl_sim_sha_two,
       asl_sim_crypto_four, asl_sim_sm3_tt, asl_sim_crypto_three, asl_sim_xar,
       asl_sim_crypto_two]
QED
