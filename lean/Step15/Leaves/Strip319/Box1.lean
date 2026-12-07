module

public import Step15.CountPlacement.Strip319

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip319

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (319/840), (8/21), (1/4), (629372303/2500000000), (9404008409/5000000000), (-1625000000000000000000/6582805885277842512397), 2⟩],
   [⟨5, (319/840), (8/21), (1/2), (5126252861/10000000000), (9404008409/5000000000), (-750000000000000000000/6582805885277842512397), 2⟩],
   (-3197754817580337775905011684342961897/10004644513444621082150000000000000000)⟩

theorem checked6 : input6.check 15 strip319Cell6 strip319Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (319/840), (8/21), (-1/2), (-622074199/1250000000), (9404008409/5000000000), (-750000000000000000000/6582805885277842512397), 2⟩],
   [⟨6, (319/840), (8/21), 0, (12957381/625000000), (9404008409/5000000000), (625000000000000000000/4114253679146928972963), 2⟩],
   (88253980678392499341/252065463376316562500)⟩

theorem checked7 : input7.check 15 strip319Cell7 strip319Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip319Box1.domain 15)
  | 6 => some ⟨strip319Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip319Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip319Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip319
