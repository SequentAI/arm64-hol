Theory aslCompleteFpsimdRestPending
Ancestors arm64Isa

Definition asl_fpsimd_three_extra_pending_def:
  asl_fpsimd_three_extra_pending (w:word32) ⇔
    w && 0xbfe0fc00w ∈ {0x2e40fc00w; 0x2ec0fc00w} ∨
    w && 0xffe0fc00w = 0x6e40ec00w ∨
    w && 0xffe0fc00w ∈
      {0x7ec01400w; 0x7e402c00w; 0x7ec02c00w; 0x5e402400w; 0x7e402400w;
       0x7ec02400w; 0x5e401c00w; 0x5e403c00w; 0x5ec03c00w} ∨
    w && 0xbfe0fc00w ∈
      {0x2ec01400w; 0x2e402c00w; 0x2ec02c00w; 0x0e402400w; 0x2e402400w;
       0x2ec02400w; 0x0e401400w; 0x2e401400w; 0x2e403c00w; 0x0e403400w;
       0x2e403400w; 0x0ec03400w; 0x2ec03400w; 0x0e400400w; 0x2e400400w;
       0x0ec00400w; 0x2ec00400w; 0x0e400c00w; 0x0ec00c00w; 0x2e401c00w;
       0x0e401c00w; 0x0e403c00w; 0x0ec03c00w; 0x0ec01400w} ∨
    (w && 0xbf20ec00w = 0x2e00e400w ∨ w && 0xbf20e400w = 0x2e00c400w) ∧
      (word_bit 22 w ∨ word_bit 23 w) ∧
      (¬word_bit 22 w ∨ ¬word_bit 23 w ∨ word_bit 30 w)
End

Definition asl_fpsimd_element_fp_pending_def:
  asl_fpsimd_element_fp_pending (w:word32) ⇔
    w && 0xbfc0f400w ∈ {0x0f40f000w; 0x0fc0f000w} ∨
    w && 0xffc0f400w ∈ {0x5f001000w; 0x5f005000w; 0x5f009000w; 0x7f009000w} ∨
    w && 0xbfc0f400w ∈ {0x0f001000w; 0x0f005000w; 0x0f009000w; 0x2f009000w} ∨
    w && 0xff80f400w ∈ {0x5f801000w; 0x5f805000w; 0x5f809000w; 0x7f809000w} ∧
      (¬word_bit 22 w ∨ ¬word_bit 21 w) ∨
    w && 0xbf80f400w ∈ {0x0f801000w; 0x0f805000w; 0x0f809000w; 0x2f809000w} ∧
      (¬word_bit 22 w ∨ word_bit 30 w ∧ ¬word_bit 21 w) ∨
    w && 0xbf009400w = 0x2f001000w ∧
      ((w2w (w >>> 22):word2) = 1w ∧ (word_bit 30 w ∨ ¬word_bit 11 w) ∨
       (w2w (w >>> 22):word2) = 2w ∧ word_bit 30 w ∧ ¬word_bit 21 w)
End

Definition asl_fpsimd_immediate_fp_pending_def:
  asl_fpsimd_immediate_fp_pending (w:word32) ⇔
    w && 0xbff8fc00w = 0x0f00fc00w ∨
    (w2w (w >>> 19):word4) ≠ 0w ∧ (w2w (w >>> 19):word4) ≠ 1w ∧
      (w && 0xff80fc00w ∈ {0x5f00fc00w; 0x7f00fc00w; 0x5f00e400w; 0x7f00e400w} ∨
       w && 0xbf80fc00w ∈ {0x0f00fc00w; 0x2f00fc00w; 0x0f00e400w; 0x2f00e400w} ∧
         (¬word_bit 22 w ∨ word_bit 30 w))
End
