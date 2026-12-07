module

public import Step15.CountPlacement.Strip319

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip319

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (319/840), (8/21), (-1/2), (-622074199/1250000000), (9404008409/5000000000), (-750000000000000000000/6582805885277842512397), 2⟩],
   [⟨6, (319/840), (8/21), 0, (12957381/625000000), (9404008409/5000000000), (625000000000000000000/4114253679146928972963), 2⟩],
   (427275450000000/806609482804213)⟩

theorem checked8 : input8.check 15 strip319Cell8 strip319Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (319/840), (8/21), 0, (12957381/625000000), (9404008409/5000000000), (625000000000000000000/4114253679146928972963), 2⟩],
   [⟨6, (319/840), (8/21), (1/2), (5180122039/10000000000), (9404008409/5000000000), (156250000000000000000/374023061740629906633), 3⟩],
   (103779767791346140053/126032731688158281250)⟩

theorem checked9 : input9.check 15 strip319Cell9 strip319Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip319Box2.domain 15)
  | 8 => some ⟨strip319Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip319Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip319Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip319
