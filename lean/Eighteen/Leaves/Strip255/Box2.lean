module

public import Eighteen.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip255

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (17/56), (32/105), (-1/2), (-4564630383/10000000000), (9764575709/5000000000), (12500000000000000000/1708800749138807991359), 2⟩],
   [⟨6, (17/56), (32/105), 0, (770136267/10000000000), (9764575709/5000000000), (450000000000000000000/1708800749138807991359), 3⟩],
   (1117060000000/1016157462307)⟩

theorem checked33 : input33.check 18 strip255Cell33 strip255Box2.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (17/56), (32/105), 0, (770136267/10000000000), (9764575709/5000000000), (450000000000000000000/1708800749138807991359), 3⟩],
   [⟨6, (17/56), (32/105), (1/2), (1436580249/2500000000), (9764575709/5000000000), (887500000000000000000/1708800749138807991359), 4⟩],
   (143013019212437759/127019682788375000)⟩

theorem checked34 : input34.check 18 strip255Cell34 strip255Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip255Box2.domain 18)
  | 33 => some ⟨strip255Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip255Cell34, input34.certify checked34⟩
  | _ => none

theorem covers2 : strip255Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip255
