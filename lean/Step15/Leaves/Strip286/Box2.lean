module

public import Step15.CountPlacement.Strip286

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip286

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input50 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (143/420), (41/120), 0, (13331797/10000000000), (3673667559/2000000000), (-50000000000000000000/734733511773612869039), 2⟩],
   [⟨5, (143/420), (41/120), (1/2), (2531005387/5000000000), (3673667559/2000000000), (19531250000000000000/95668426032385665399), 3⟩],
   (12566925000000/17064035037829)⟩

theorem checked50 : input50.check 15 strip286Cell50 strip286Box2.domain := by decide +kernel

def input51 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (143/420), (41/120), (-1/2), (-2058369963/5000000000), (3673667559/2000000000), (19531250000000000000/95668426032385665399), 3⟩],
   [⟨6, (143/420), (41/120), 0, (1429026451/10000000000), (3673667559/2000000000), (136718750000000000000/287005278097156996197), 3⟩],
   (38249426488651813953/36096997195407500000)⟩

theorem checked51 : input51.check 15 strip286Cell51 strip286Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip286Box2.domain 15)
  | 50 => some ⟨strip286Cell50, input50.certify checked50⟩
  | 51 => some ⟨strip286Cell51, input51.certify checked51⟩
  | _ => none

theorem covers2 : strip286Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip286
