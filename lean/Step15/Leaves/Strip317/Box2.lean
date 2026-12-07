module

public import Step15.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip317

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (317/840), (53/140), (-1/2), (-154708017/312500000), (3757034219/2000000000), (-156250000000000000000/1643702470663395183671), 2⟩],
   [⟨6, (317/840), (53/140), 0, (63378009/2500000000), (3757034219/2000000000), (78125000000000000000/456584019722973785727), 2⟩],
   (34110225000000/57402935858713)⟩

theorem checked3 : input3.check 15 strip317Cell3 strip317Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (317/840), (53/140), 0, (63378009/2500000000), (3757034219/2000000000), (78125000000000000000/456584019722973785727), 2⟩],
   [⟨6, (317/840), (53/140), (1/2), (5219407809/10000000000), (3757034219/2000000000), (1796875000000000000000/4109256177506764071543), 3⟩],
   (1917189806348074293/2296117434348520000)⟩

theorem checked4 : input4.check 15 strip317Cell4 strip317Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip317Box2.domain 15)
  | 3 => some ⟨strip317Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip317Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip317Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip317
