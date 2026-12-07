module

public import Step15.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip313

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (313/840), (209/560), 0, 0, (18732006673/10000000000), (-1675000000000000000000/5244961867674893895517), 2⟩, ⟨5, (209/560), (157/420), 0, 0, (18738034731/10000000000), (-42500000000000000000000/131166243101046173502587), 2⟩],
   [⟨5, (313/840), (157/420), (1/4), (2468308267/10000000000), (18738034731/10000000000), (-25000000000000000000000/131166243101046173502587), 2⟩],
   (-3251579566981700991498254062692093/5850793222606674057500000000000000)⟩

theorem checked2 : input2.check 15 strip313Cell2 strip313Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨5, (313/840), (157/420), (1/4), (2468308267/10000000000), (18738034731/10000000000), (-25000000000000000000000/131166243101046173502587), 2⟩],
   [⟨5, (313/840), (157/420), (1/2), (1011640729/2000000000), (18738034731/10000000000), (-7500000000000000000000/131166243101046173502587), 2⟩],
   (-6516313576171875000/44466028491810722837)⟩

theorem checked3 : input3.check 15 strip313Cell3 strip313Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (313/840), (157/420), (-1/2), (-489008309/1000000000), (18738034731/10000000000), (-7500000000000000000000/131166243101046173502587), 2⟩],
   [⟨6, (313/840), (157/420), 0, (88827009/2500000000), (18738034731/10000000000), (214843750000000000000/1024736274438991593003), 3⟩],
   (22014394098586408323/62307908487199843750)⟩

theorem checked4 : input4.check 15 strip313Cell4 strip313Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip313Box1.domain 15)
  | 2 => some ⟨strip313Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip313Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip313Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip313Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip313
