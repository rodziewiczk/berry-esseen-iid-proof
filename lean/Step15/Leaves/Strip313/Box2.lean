module

public import Step15.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip313

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨6, (313/840), (157/420), (-1/2), (-489008309/1000000000), (18738034731/10000000000), (-7500000000000000000000/131166243101046173502587), 2⟩],
   [⟨6, (313/840), (157/420), 0, (88827009/2500000000), (18738034731/10000000000), (214843750000000000000/1024736274438991593003), 3⟩],
   (289039275000000/398770614318079)⟩

theorem checked5 : input5.check 15 strip313Cell5 strip313Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (313/840), (157/420), 0, (88827009/2500000000), (18738034731/10000000000), (214843750000000000000/1024736274438991593003), 3⟩],
   [⟨6, (313/840), (157/420), (1/2), (1061500137/2000000000), (18738034731/10000000000), (488281250000000000000/1024736274438991593003), 3⟩],
   (1710719813521306424151/1993853071590395000000)⟩

theorem checked6 : input6.check 15 strip313Cell6 strip313Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip313Box2.domain 15)
  | 5 => some ⟨strip313Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip313Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip313Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip313
