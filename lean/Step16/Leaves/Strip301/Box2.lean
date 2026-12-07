module

public import Step16.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip301

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (43/120), (151/420), (-1/2), (-4962902077/10000000000), (1919443419/1000000000), (-13250000000/100770779487), 2⟩],
   [⟨6, (43/120), (151/420), 0, (50651731/2500000000), (1919443419/1000000000), (13000000000000000000000/100770779508025192694877), 2⟩],
   (382992000000/793830040003)⟩

theorem checked5 : input5.check 16 strip301Cell5 strip301Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (43/120), (151/420), 0, (50651731/2500000000), (1919443419/1000000000), (13000000000000000000000/100770779508025192694877), 2⟩],
   [⟨6, (43/120), (151/420), (1/2), (5191979073/10000000000), (1919443419/1000000000), (39250000000000000000000/100770779508025192694877), 3⟩],
   (10043129375278407/11102518042000000)⟩

theorem checked6 : input6.check 16 strip301Cell6 strip301Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip301Box2.domain 16)
  | 5 => some ⟨strip301Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip301Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip301Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip301
