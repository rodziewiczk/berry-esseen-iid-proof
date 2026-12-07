module

public import Step15.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip313

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (313/840), (157/420), (-1/2), (-4764745491/10000000000), (18738034731/10000000000), (-77500000000000000000000/131166243101046173502587), 3⟩],
   [⟨5, (313/840), (209/560), 0, 0, (18732006673/10000000000), (-1675000000000000000000/5244961867674893895517), 2⟩, ⟨5, (209/560), (157/420), 0, 0, (18738034731/10000000000), (-42500000000000000000000/131166243101046173502587), 2⟩],
   (-13005643021737209548244010116505810027/13895645034592641259697265625000000000)⟩

theorem checked0 : input0.check 15 strip313Cell0 strip313Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (313/840), (209/560), 0, 0, (18732006673/10000000000), (-1675000000000000000000/5244961867674893895517), 2⟩, ⟨5, (209/560), (157/420), 0, 0, (18738034731/10000000000), (-42500000000000000000000/131166243101046173502587), 2⟩],
   [⟨5, (313/840), (157/420), (1/2), (1011640729/2000000000), (18738034731/10000000000), (-7500000000000000000000/131166243101046173502587), 2⟩],
   (-2489141764805658416255781/4185041328065548426450000)⟩

theorem checked1 : input1.check 15 strip313Cell1 strip313Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip313Box0.domain 15)
  | 0 => some ⟨strip313Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip313Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip313Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip313
