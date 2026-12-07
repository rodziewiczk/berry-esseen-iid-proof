module

public import Step15.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip280

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨5, (1/3), (281/840), 0, (12339043/1250000000), (18273654413/10000000000), (-7812500000000000000/799472380389069362367), 2⟩],
   [⟨5, (1/3), (281/840), (1/2), (32098969/62500000), (18273654413/10000000000), (117187500000000000000/444151322532621559247), 3⟩],
   (4488187500/4714045207)⟩

theorem checked12 : input12.check 15 strip280Cell12 strip280Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (1/3), (281/840), (-1/2), (-59953093/156250000), (18273654413/10000000000), (117187500000000000000/444151322532621559247), 3⟩],
   [⟨6, (1/3), (281/840), 0, (177961631/1000000000), (18273654413/10000000000), (2148437500000000000000/3997361902793594033223), 4⟩],
   (1458832870523497239/1300426264000000000)⟩

theorem checked13 : input13.check 15 strip280Cell13 strip280Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip280Box2.domain 15)
  | 12 => some ⟨strip280Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip280Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip280Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip280
