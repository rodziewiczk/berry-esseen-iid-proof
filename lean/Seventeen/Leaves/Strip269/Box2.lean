module

public import Seventeen.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip269

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (269/840), (9/28), (-1/2), (-2303877867/5000000000), (9627964691/5000000000), (1250000000000000000000/67395752846835006741147), 2⟩],
   [⟨6, (269/840), (9/28), 0, (367843509/5000000000), (9627964691/5000000000), (6250000000000000000000/22465250948945002247049), 3⟩],
   (6520837750000/5972030956137)⟩

theorem checked12 : input12.check 17 strip269Cell12 strip269Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (269/840), (9/28), 0, (367843509/5000000000), (9627964691/5000000000), (6250000000000000000000/22465250948945002247049), 3⟩],
   [⟨6, (269/840), (9/28), (1/2), (5695979151/10000000000), (9627964691/5000000000), (36250000000000000000000/67395752846835006741147), 4⟩],
   (589601653299246609/497669246344750000)⟩

theorem checked13 : input13.check 17 strip269Cell13 strip269Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip269Box2.domain 17)
  | 12 => some ⟨strip269Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip269Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip269Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip269
