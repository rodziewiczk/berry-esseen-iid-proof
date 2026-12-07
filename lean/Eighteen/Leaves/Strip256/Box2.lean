module

public import Eighteen.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip256

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input29 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (32/105), (257/840), (-1/2), (-4594052087/10000000000), (391009943/200000000), (-500000000000000000000/136853480016993102796377), 2⟩],
   [⟨6, (32/105), (257/840), 0, (727044927/10000000000), (391009943/200000000), (43125000000000000000/171066850058404805351), 3⟩],
   (117814921875/112007918212)⟩

theorem checked29 : input29.check 18 strip256Cell29 strip256Box2.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (32/105), (257/840), 0, (727044927/10000000000), (391009943/200000000), (43125000000000000000/171066850058404805351), 3⟩],
   [⟨6, (32/105), (257/840), (1/2), (5705491059/10000000000), (391009943/200000000), (86875000000000000000/171066850058404805351), 4⟩],
   (2586749273834403783/2312421537280000000)⟩

theorem checked30 : input30.check 18 strip256Cell30 strip256Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip256Box2.domain 18)
  | 29 => some ⟨strip256Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip256Cell30, input30.certify checked30⟩
  | _ => none

theorem covers2 : strip256Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip256
