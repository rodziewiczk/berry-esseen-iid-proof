module

public import Step16.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip301

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(13/16),
   [(7/4)],
   [⟨6, (43/120), (151/420), (-1/2), (-4962902077/10000000000), (1919443419/1000000000), (-13250000000/100770779487), 2⟩],
   [⟨6, (43/120), (151/420), 0, (50651731/2500000000), (1919443419/1000000000), (13000000000000000000000/100770779508025192694877), 2⟩],
   (382992000000/793830040003)⟩

theorem checked7 : input7.check 16 strip301Cell7 strip301Box3.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (43/120), (151/420), 0, (50651731/2500000000), (1919443419/1000000000), (13000000000000000000000/100770779508025192694877), 2⟩],
   [⟨6, (43/120), (151/420), (1/2), (5191979073/10000000000), (1919443419/1000000000), (39250000000000000000000/100770779508025192694877), 3⟩],
   (26589410743443009831/19845751000075000000)⟩

theorem checked8 : input8.check 16 strip301Cell8 strip301Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip301Box3.domain 16)
  | 7 => some ⟨strip301Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip301Cell8, input8.certify checked8⟩
  | _ => none

theorem covers3 : strip301Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip301
