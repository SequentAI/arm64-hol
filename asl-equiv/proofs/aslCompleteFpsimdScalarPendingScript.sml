Theory aslCompleteFpsimdScalarPending
Ancestors arm64Isa

Definition asl_fpsimd_scalar_pending_def:
  asl_fpsimd_scalar_pending (w:word32) ⇔
    w && 0xfffffc00w ∈
      {0x1e634000w; 0x1e7e0000w; 0x1ee60000w; 0x1ee70000w;
       0x9ee60000w; 0x9ee70000w} ∨
    w && 0xffbffc00w ∈ {0x1e28c000w; 0x1e284000w; 0x1e29c000w; 0x1e294000w} ∨
    w && 0xff3e7c00w = 0x1e224000w ∧
      (w2w (w >>> 15) : word2) ≠ 2w ∧
      (w2w (w >>> 15) : word2) ≠ w2w (w >>> 22) ∧
      (w2w (w >>> 22) : word2) ≠ 2w ∨
    (w2w (w >>> 22) : word2) ≠ 2w ∧
      (w && 0xff3ffc00w ∈
        {0x1e264000w; 0x1e27c000w; 0x1e254000w; 0x1e244000w;
         0x1e24c000w; 0x1e274000w; 0x1e25c000w} ∨
       w && 0xff20fc00w ∈
        {0x1e204800w; 0x1e206800w; 0x1e205800w; 0x1e207800w; 0x1e208800w} ∨
       w && 0xff200c10w ∈ {0x1e200400w; 0x1e200410w} ∨
       (w2w (w >>> 22) : word2) ≠ 1w ∧
         (w && 0xff3ffc00w ∈ {0x1e20c000w; 0x1e204000w; 0x1e214000w; 0x1e21c000w} ∨
          w && 0xff20fc00w ∈ {0x1e202800w; 0x1e203800w; 0x1e201800w; 0x1e200800w} ∨
          w && 0xff20fc17w ∈ {0x1e202000w; 0x1e202010w} ∨
          w && 0x7f3ffc00w ∈ {0x1e200000w; 0x1e220000w; 0x1e230000w}) ∨
       w && 0xff200c00w = 0x1e200c00w ∨
       w && 0xff208000w ∈ {0x1f000000w; 0x1f008000w; 0x1f200000w; 0x1f208000w} ∨
       w && 0xff201fe0w = 0x1e201000w ∨
       w && 0x7f3ffc00w ∈
        {0x1e240000w; 0x1e250000w; 0x1e300000w; 0x1e310000w;
         0x1e210000w; 0x1e280000w; 0x1e290000w; 0x1e380000w; 0x1e390000w} ∨
       w && 0x7f3f0000w ∈ {0x1e180000w; 0x1e190000w; 0x1e020000w; 0x1e030000w} ∧
         (word_bit 31 w ∨ word_bit 15 w))
End
