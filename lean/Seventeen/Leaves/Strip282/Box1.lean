module

public import Seventeen.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip282

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input36 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (47/140), (283/840), (-1/2), (-4891749063/10000000000), (487198563/250000000), (-47750000000000000000000/409246792854101105648283), 2⟩],
   [⟨6, (47/140), (283/840), 0, (9091831/312500000), (487198563/250000000), (11181640625000000000/79931014246247183733), 2⟩],
   (279265000000/503453445351)⟩

theorem checked36 : input36.check 17 strip282Cell36 strip282Box1.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (47/140), (283/840), 0, (9091831/312500000), (487198563/250000000), (11181640625000000000/79931014246247183733), 2⟩],
   [⟨6, (47/140), (283/840), (1/2), (1321194719/2500000000), (487198563/250000000), (31689453125000000000/79931014246247183733), 3⟩],
   (5125269049580564353/5160397814847750000)⟩

theorem checked37 : input37.check 17 strip282Cell37 strip282Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip282Box1.domain 17)
  | 36 => some ⟨strip282Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip282Cell37, input37.certify checked37⟩
  | _ => none

theorem covers1 : strip282Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip282
