module

public import Step15.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip250

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (25/84), (251/840), (-1/2), (-4544248677/10000000000), (4432011313/2500000000), (-68750000000000000000000/124096316751682875581849), 3⟩],
   [⟨4, (25/84), (251/840), 0, (15518323/1000000000), (4432011313/2500000000), (-33750000000000000000000/124096316751682875581849), 2⟩],
   (-163966608645247176927249376603890873/204020344746935898437500000000000000)⟩

theorem checked4 : input4.check 15 strip250Cell4 strip250Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (25/84), (251/840), 0, (15518323/1000000000), (4432011313/2500000000), (-33750000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (25/84), (251/840), (1/16), (193651017/2500000000), (4432011313/2500000000), (-29375000000000000000000/124096316751682875581849), 2⟩],
   (-50199385354453125/67897970731780267)⟩

theorem checked5 : input5.check 15 strip250Cell5 strip250Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (25/84), (167/560), (1/16), (869734407/10000000000), (8858947289/5000000000), (-7187500000000000000000/31006315506773635515473), 2⟩],
   [⟨4, (25/84), (167/560), (1/8), (1495368883/10000000000), (8858947289/5000000000), (-6093750000000000000000/31006315506773635515473), 2⟩],
   (-1262758156378574312059113/1882994559908791922656250)⟩

theorem checked6 : input6.check 15 strip250Cell6 strip250Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (167/560), (251/840), (1/16), (868960329/10000000000), (4432011313/2500000000), (-29375000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (167/560), (251/840), (1/8), (93400327/625000000), (4432011313/2500000000), (-25000000000000000000000/124096316751682875581849), 2⟩],
   (-8418116446283801765659641/12588168692365736450500000)⟩

theorem checked7 : input7.check 15 strip250Cell7 strip250Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip250Box1.domain 15)
  | 4 => some ⟨strip250Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip250Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip250Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip250Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip250Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip250
