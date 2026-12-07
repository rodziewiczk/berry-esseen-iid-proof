module

public import Eighteen.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip247

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (247/840), (31/105), 0, (118002559/10000000000), (19352793397/10000000000), (-5500000000000000000000/33867388439993637964071), 2⟩],
   [⟨5, (247/840), (31/105), (1/2), (1032094931/2000000000), (19352793397/10000000000), (162500000000000000000/1693369422371312089327), 2⟩],
   (29155266000000/66734157781421)⟩

theorem checked10 : input10.check 18 strip247Cell10 strip247Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (247/840), (31/105), (-1/2), (-1070463343/2500000000), (19352793397/10000000000), (162500000000000000000/1693369422371312089327), 2⟩],
   [⟨6, (247/840), (31/105), 0, (232961587/2000000000), (19352793397/10000000000), (600000000000000000000/1693369422371312089327), 3⟩],
   (507051930300030094077/417088486133881250000)⟩

theorem checked11 : input11.check 18 strip247Cell11 strip247Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip247Box2.domain 18)
  | 10 => some ⟨strip247Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip247Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip247Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip247
