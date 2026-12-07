module

public import Seventeen.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip256

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (32/105), (257/840), 0, (101318071/10000000000), (18999668067/10000000000), (-42250000000000000000000/398993029310592592778133), 2⟩],
   [⟨5, (32/105), (257/840), (1/2), (5145414531/10000000000), (18999668067/10000000000), (3137500000000000000000/19949651469863729046993), 2⟩],
   (292355546875/448031672848)⟩

theorem checked10 : input10.check 17 strip256Cell10 strip256Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨6, (32/105), (257/840), (-1/2), (-4131011551/10000000000), (18999668067/10000000000), (3137500000000000000000/19949651469863729046993), 2⟩],
   [⟨6, (32/105), (257/840), 0, (276833377/2000000000), (18999668067/10000000000), (8387500000000000000000/19949651469863729046993), 3⟩],
   (67252229701026375033/57348054124544000000)⟩

theorem checked11 : input11.check 17 strip256Cell11 strip256Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip256Box2.domain 17)
  | 10 => some ⟨strip256Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip256Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip256Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip256
