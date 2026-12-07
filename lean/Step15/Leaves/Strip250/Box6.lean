module

public import Step15.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip250

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input48 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (25/84), (251/840), (-1/2), (-881463943/2000000000), (4432011313/2500000000), (19531250000000000000/1939004949669153133383), 2⟩],
   [⟨5, (25/84), (251/840), (-1/4), (-1673086457/10000000000), (4432011313/2500000000), (97656250000000000000/646334983223051044461), 2⟩],
   (5744880000/9634090117)⟩

theorem checked48 : input48.check 15 strip250Cell48 strip250Box6.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (25/84), (251/840), (-1/4), (-1673086457/10000000000), (4432011313/2500000000), (97656250000000000000/646334983223051044461), 2⟩],
   [⟨5, (25/84), (251/840), 0, (1000596453/10000000000), (4432011313/2500000000), (566406250000000000000/1939004949669153133383), 3⟩],
   (10771650000/9634090117)⟩

theorem checked49 : input49.check 15 strip250Cell49 strip250Box6.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (25/84), (251/840), 0, (1000596453/10000000000), (4432011313/2500000000), (566406250000000000000/1939004949669153133383), 3⟩],
   [⟨5, (25/84), (251/840), (1/2), (5971392843/10000000000), (4432011313/2500000000), (371093750000000000000/646334983223051044461), 4⟩],
   (186696415646977006197/120426126462500000000)⟩

theorem checked50 : input50.check 15 strip250Cell50 strip250Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip250Box6.domain 15)
  | 48 => some ⟨strip250Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip250Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip250Cell50, input50.certify checked50⟩
  | _ => none

theorem covers6 : strip250Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip250
