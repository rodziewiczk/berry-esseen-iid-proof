module

public import Eighteen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip254

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (127/420), (17/56), (-1/2), (-4533955519/10000000000), (19507651561/10000000000), (3814697265625000/208364198194777317), 2⟩],
   [⟨6, (127/420), (17/56), 0, (81455483/1000000000), (19507651561/10000000000), (19073486328125000/69454732731592439), 3⟩],
   (215373322300505250497/189895735597660000000)⟩

theorem checked11 : input11.check 18 strip254Cell11 strip254Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(3/4),
   [(1/8)],
   [⟨6, (5449132231545293/18000000000000000), (17/56), 0, (437189743/5000000000), (19507651561/10000000000), (19073486328125000/69454732731592439), 3⟩],
   [⟨6, (5449132231545293/18000000000000000), (17/56), (1/2), (5848282209/10000000000), (19507651561/10000000000), (110626220703125000/208364198194777317), 4⟩],
   (356025287884508679393000000000000000000000/314216615294918182386835129886250499853131)⟩

theorem checked12 : input12.check 18 strip254Cell12 strip254Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip254Box2.domain 18)
  | 11 => some ⟨strip254Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip254Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip254Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip254
