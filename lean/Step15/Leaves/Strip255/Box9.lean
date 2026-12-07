module

public import Step15.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip255

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input49 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/56), (571279585890071/1875000000000000), (-1/2), (-4537859581/10000000000), (17826289001/10000000000), (-175591717801420000000/4456572249891046597449), 2⟩],
   [⟨5, (17/56), (571279585890071/1875000000000000), (-1/4), (-924391583/5000000000), (17826289001/10000000000), (6241781697202500000/61896836817506154389), 2⟩],
   (1228766000000/3048472386921)⟩

theorem checked49 : input49.check 15 strip255Cell49 strip255Box9.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/56), (32/105), (-1/4), (-1862848769/10000000000), (17827594601/10000000000), (390625000000000000000/3899786319104312123739), 2⟩],
   [⟨5, (17/56), (32/105), 0, (786702453/10000000000), (17827594601/10000000000), (312500000000000000000/1299928773034770707913), 3⟩],
   (2792650000000/3048472386921)⟩

theorem checked50 : input50.check 15 strip255Cell50 strip255Box9.domain := by decide +kernel

def input51 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/56), (32/105), 0, (786702453/10000000000), (17827594601/10000000000), (312500000000000000000/1299928773034770707913), 3⟩],
   [⟨5, (17/56), (32/105), (1/2), (115377099/200000000), (17827594601/10000000000), (2031250000000000000000/3899786319104312123739), 4⟩],
   (143117688148117415887/95264762091281250000)⟩

theorem checked51 : input51.check 15 strip255Cell51 strip255Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip255Box9.domain 15)
  | 49 => some ⟨strip255Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip255Cell50, input50.certify checked50⟩
  | 51 => some ⟨strip255Cell51, input51.certify checked51⟩
  | _ => none

theorem covers9 : strip255Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip255
