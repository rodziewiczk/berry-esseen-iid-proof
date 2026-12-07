module

public import Step16.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip301

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (43/120), (151/420), (-3/4), (-93772389/125000000), (1919443419/1000000000), (-26375000000/100770779487), 2⟩],
   [⟨6, (43/120), (151/420), (-1/2), (-4962902077/10000000000), (1919443419/1000000000), (-13250000000/100770779487), 2⟩],
   (-1442732090782866434707990234305639/3696131596372563261718750000000000)⟩

theorem checked3 : input3.check 16 strip301Cell3 strip301Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (43/120), (151/420), (-1/2), (-4962902077/10000000000), (1919443419/1000000000), (-13250000000/100770779487), 2⟩],
   [⟨6, (43/120), (151/420), 0, (50651731/2500000000), (1919443419/1000000000), (13000000000000000000000/100770779508025192694877), 2⟩],
   (819727421523569073/2480718875009375000)⟩

theorem checked4 : input4.check 16 strip301Cell4 strip301Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip301Box1.domain 16)
  | 3 => some ⟨strip301Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip301Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip301Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip301
