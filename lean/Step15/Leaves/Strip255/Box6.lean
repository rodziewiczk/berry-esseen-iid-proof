module

public import Step15.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip255

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input44 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (17/56), (32/105), (-3/4), (-7225676791/10000000000), (17827594601/10000000000), (-1875000000000000000000/10399430182016240256689), 2⟩],
   [⟨5, (17/56), (32/105), (-1/2), (-1137945823/2500000000), (17827594601/10000000000), (-1250000000000000000000/31198290546048720770067), 2⟩],
   (-3351033345167403083696998397989341192737408418003/19876386801943582064819335937500000000000000000000)⟩

theorem checked44 : input44.check 15 strip255Cell44 strip255Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip255Box6.domain 15)
  | 44 => some ⟨strip255Cell44, input44.certify checked44⟩
  | _ => none

theorem covers6 : strip255Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip255
