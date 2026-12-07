module

public import Step15.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip326

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (163/420), (109/280), 0, (3453153/500000000), (4721053381/2500000000), (19531250000000000000/229495650482015408421), 2⟩],
   [⟨6, (163/420), (109/280), (1/2), (5066470913/10000000000), (4721053381/2500000000), (722656250000000000000/2065460854338138675789), 3⟩],
   (800808361447944281733/1020708674117690000000)⟩

theorem checked7 : input7.check 15 strip326Cell7 strip326Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip326Box3.domain 15)
  | 7 => some ⟨strip326Cell7, input7.certify checked7⟩
  | _ => none

theorem covers3 : strip326Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip326
