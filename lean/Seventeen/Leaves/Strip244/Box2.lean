module

public import Seventeen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip244

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (61/210), (7/24), 0, (314546317/10000000000), (9370369227/5000000000), (125000000000000000000/5622221536715854573461), 2⟩],
   [⟨5, (61/210), (7/24), (1/2), (5346560739/10000000000), (9370369227/5000000000), (1625000000000000000000/5622221536715854573461), 3⟩],
   (49429905000000/41262435677543)⟩

theorem checked7 : input7.check 17 strip244Cell7 strip244Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (61/210), (7/24), (-1/2), (-3468232693/10000000000), (9370369227/5000000000), (1625000000000000000000/5622221536715854573461), 3⟩],
   [⟨6, (61/210), (7/24), 0, (553039503/2500000000), (9370369227/5000000000), (3125000000000000000000/5622221536715854573461), 4⟩],
   (1069537837842856144791/825248713550860000000)⟩

theorem checked8 : input8.check 17 strip244Cell8 strip244Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip244Box2.domain 17)
  | 7 => some ⟨strip244Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip244Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip244Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip244
