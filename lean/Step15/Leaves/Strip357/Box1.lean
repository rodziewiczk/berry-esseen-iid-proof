module

public import Step15.CountPlacement.Strip357

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip357

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨7, (17/40), (179/420), (-1/2), (-4786295773/10000000000), (1915276041/1000000000), (39062500000000000000/698277723358256492157), 2⟩],
   [⟨7, (17/40), (179/420), 0, (256200981/5000000000), (1915276041/1000000000), (664062500000000000000/2094833170074769476471), 3⟩],
   (152563164542958349/241610140419125000)⟩

theorem checked3 : input3.check 15 strip357Cell3 strip357Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip357Box1.domain 15)
  | 3 => some ⟨strip357Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip357Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip357
