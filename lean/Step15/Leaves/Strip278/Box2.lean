module

public import Step15.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip278

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨5, (139/420), (93/280), 0, (133387427/10000000000), (18241051763/10000000000), (39062500000000000000/3990230073133894562679), 2⟩],
   [⟨5, (139/420), (93/280), (1/2), (12915291/25000000), (18241051763/10000000000), (1132812500000000000000/3990230073133894562679), 3⟩],
   (11781492187500/11487153041671)⟩

theorem checked10 : input10.check 15 strip278Cell10 strip278Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (139/420), (93/280), (-1/2), (-3732859213/10000000000), (18241051763/10000000000), (1132812500000000000000/3990230073133894562679), 3⟩],
   [⟨6, (139/420), (93/280), 0, (1907572361/10000000000), (18241051763/10000000000), (39062500000000000000/70004036370770080047), 4⟩],
   (84228383836104822531/73517779466694400000)⟩

theorem checked11 : input11.check 15 strip278Cell11 strip278Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip278Box2.domain 15)
  | 10 => some ⟨strip278Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip278Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip278Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip278
