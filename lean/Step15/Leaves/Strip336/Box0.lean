module

public import Step15.CountPlacement.Strip336

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip336

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [],
   [⟨5, (2/5), (337/840), 0, (259704963/10000000000), (2372877397/1250000000), (-2850000000000000000000/5315245368962480561771), 3⟩],
   [⟨5, (2/5), (337/840), (1/2), (681813103/1250000000), (2372877397/1250000000), (-1450000000000000000000/5315245368962480561771), 2⟩],
   (-9613886464644657182115527912377851/12089929704571016000000000000000000)⟩

theorem checked0 : input0.check 15 strip336Cell0 strip336Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (2/5), (337/840), (-1/2), (-2545585493/5000000000), (2372877397/1250000000), (-1450000000000000000000/5315245368962480561771), 2⟩],
   [⟨6, (2/5), (673/1680), 0, 0, (18978357147/10000000000), (-78125000000000000000/16606062501655977794507), 2⟩, ⟨6, (673/1680), (337/840), 0, 0, (2372877397/1250000000), (-50000000000000000000/5315245368962480561771), 2⟩],
   (-32307804668100370554321/54162885076478151680000)⟩

theorem checked1 : input1.check 15 strip336Cell1 strip336Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip336Box0.domain 15)
  | 0 => some ⟨strip336Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip336Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip336Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip336
