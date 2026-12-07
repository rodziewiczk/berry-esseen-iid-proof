module

public import Eighteen.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip257

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (257/840), (43/140), (-1/2), (-115556143/250000000), (9785844629/5000000000), (-2000000000000000000000/137001824780175793306701), 2⟩],
   [⟨6, (257/840), (43/140), 0, (342628533/5000000000), (9785844629/5000000000), (18750000000000000000/77841945914719641907), 3⟩],
   (231231420000000/230145229021213)⟩

theorem checked23 : input23.check 18 strip257Cell23 strip257Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (257/840), (43/140), 0, (342628533/5000000000), (9785844629/5000000000), (18750000000000000000/77841945914719641907), 3⟩],
   [⟨6, (257/840), (43/140), (1/2), (5665946161/10000000000), (9785844629/5000000000), (425000000000000000000/856261405061916060977), 3⟩],
   (1598628343238022159/1438407681382581250)⟩

theorem checked24 : input24.check 18 strip257Cell24 strip257Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip257Box2.domain 18)
  | 23 => some ⟨strip257Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip257Cell24, input24.certify checked24⟩
  | _ => none

theorem covers2 : strip257Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip257
