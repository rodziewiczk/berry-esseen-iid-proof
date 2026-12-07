module

public import Step15.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip255

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input45 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/56), (32/105), (-3/4), (-7225676791/10000000000), (17827594601/10000000000), (-1875000000000000000000/10399430182016240256689), 2⟩],
   [⟨5, (17/56), (32/105), (-1/2), (-1137945823/2500000000), (17827594601/10000000000), (-1250000000000000000000/31198290546048720770067), 2⟩],
   (-32500208958684426916415173608734427993/324630348633820297900000000000000000000)⟩

theorem checked45 : input45.check 15 strip255Cell45 strip255Box7.domain := by decide +kernel

def input46 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/56), (32/105), (-1/2), (-1137945823/2500000000), (17827594601/10000000000), (-1250000000000000000000/31198290546048720770067), 2⟩],
   [⟨5, (17/56), (32/105), 0, (786702453/10000000000), (17827594601/10000000000), (312500000000000000000/1299928773034770707913), 3⟩],
   (36237708585762316073/95264762091281250000)⟩

theorem checked46 : input46.check 15 strip255Cell46 strip255Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip255Box7.domain 15)
  | 45 => some ⟨strip255Cell45, input45.certify checked45⟩
  | 46 => some ⟨strip255Cell46, input46.certify checked46⟩
  | _ => none

theorem covers7 : strip255Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip255
