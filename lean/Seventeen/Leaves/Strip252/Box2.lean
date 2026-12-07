module

public import Seventeen.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip252

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (3/10), (253/840), 0, (156778147/10000000000), (3783158017/2000000000), (-25250000000000000000000/397231591757095314620247), 2⟩],
   [⟨5, (3/10), (253/840), (1/2), (2598465531/5000000000), (3783158017/2000000000), (906250000000000000000/4513995361861100858757), 3⟩],
   (39895000000/48117044787)⟩

theorem checked7 : input7.check 17 strip252Cell7 strip252Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (3/10), (253/840), (-1/2), (-3936913761/10000000000), (3783158017/2000000000), (906250000000000000000/4513995361861100858757), 3⟩],
   [⟨6, (3/10), (253/840), 0, (408205373/2500000000), (3783158017/2000000000), (23093750000000000000000/49653948980472109446327), 4⟩],
   (77617875712453281/64156059716000000)⟩

theorem checked8 : input8.check 17 strip252Cell8 strip252Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip252Box2.domain 17)
  | 7 => some ⟨strip252Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip252Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip252Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip252
