module

public import Eighteen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip246

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), 0, (31654799/2500000000), (19330041651/10000000000), (-2050000000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (41/140), (247/840), (1/2), (5168355443/10000000000), (19330041651/10000000000), (181250000000000000000/1691378644581516204853), 2⟩],
   (893648000000/1847143097019)⟩

theorem checked10 : input10.check 18 strip246Cell10 strip246Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (41/140), (247/840), (-1/2), (-848028843/2000000000), (19330041651/10000000000), (181250000000000000000/1691378644581516204853), 2⟩],
   [⟨6, (41/140), (247/840), 0, (48831827/400000000), (19330041651/10000000000), (56250000000000000000/153761694961956018623), 3⟩],
   (56995612880214379861/46178577425475000000)⟩

theorem checked11 : input11.check 18 strip246Cell11 strip246Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip246Box2.domain 18)
  | 10 => some ⟨strip246Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip246Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip246Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip246
