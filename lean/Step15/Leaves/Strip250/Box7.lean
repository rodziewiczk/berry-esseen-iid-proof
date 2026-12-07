module

public import Step15.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip250

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input51 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (25/84), (251/840), (-1/2), (-881463943/2000000000), (4432011313/2500000000), (19531250000000000000/1939004949669153133383), 2⟩],
   [⟨5, (25/84), (251/840), 0, (1000596453/10000000000), (4432011313/2500000000), (566406250000000000000/1939004949669153133383), 3⟩],
   (10771650000/9634090117)⟩

theorem checked51 : input51.check 15 strip250Cell51 strip250Box7.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (25/84), (251/840), 0, (1000596453/10000000000), (4432011313/2500000000), (566406250000000000000/1939004949669153133383), 3⟩],
   [⟨5, (25/84), (251/840), (1/2), (5971392843/10000000000), (4432011313/2500000000), (371093750000000000000/646334983223051044461), 4⟩],
   (86137926398180834121/60213063231250000000)⟩

theorem checked52 : input52.check 15 strip250Cell52 strip250Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip250Box7.domain 15)
  | 51 => some ⟨strip250Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip250Cell52, input52.certify checked52⟩
  | _ => none

theorem covers7 : strip250Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip250
