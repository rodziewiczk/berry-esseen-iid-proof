module

public import Step15.CountPlacement.Strip336

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip336

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (2/5), (337/840), (-1/2), (-2545585493/5000000000), (2372877397/1250000000), (-1450000000000000000000/5315245368962480561771), 2⟩],
   [⟨6, (2/5), (673/1680), 0, 0, (18978357147/10000000000), (-78125000000000000000/16606062501655977794507), 2⟩, ⟨6, (673/1680), (337/840), 0, 0, (2372877397/1250000000), (-50000000000000000000/5315245368962480561771), 2⟩],
   0⟩

theorem checked2 : input2.check 15 strip336Cell2 strip336Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (2/5), (673/1680), 0, 0, (18978357147/10000000000), (-78125000000000000000/16606062501655977794507), 2⟩, ⟨6, (673/1680), (337/840), 0, 0, (2372877397/1250000000), (-50000000000000000000/5315245368962480561771), 2⟩],
   [⟨6, (2/5), (337/840), (1/2), (992904479/2000000000), (2372877397/1250000000), (29296875000000000000/115348206815284034053), 3⟩],
   (134889842448541717/391918358800000000)⟩

theorem checked3 : input3.check 15 strip336Cell3 strip336Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip336Box1.domain 15)
  | 2 => some ⟨strip336Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip336Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip336Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip336
