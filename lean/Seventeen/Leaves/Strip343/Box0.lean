module

public import Seventeen.CountPlacement.Strip343

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip343

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (49/120), (43/105), 0, (111420251/10000000000), (10137602037/5000000000), (-50500000000000000000000/106444821370585896886611), 3⟩],
   [⟨6, (49/120), (43/105), (1/2), (5283464579/10000000000), (10137602037/5000000000), (-24250000000000000000000/106444821370585896886611), 2⟩],
   (-655298852670677037734089479981687/941811754382233303222656250000000)⟩

theorem checked0 : input0.check 17 strip343Cell0 strip343Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (49/120), (43/105), (-1/2), (-128205849/250000000), (10137602037/5000000000), (-24250000000000000000000/106444821370585896886611), 2⟩],
   [⟨7, (49/120), (229/560), 0, 0, (633458537/312500000), (562500000000000000000/23649118716647211779411), 2⟩, ⟨7, (229/560), (43/105), 0, 0, (10137602037/5000000000), (4000000000000000000000/212889642784516036164777), 2⟩],
   (119685000000/1221440627449)⟩

theorem checked1 : input1.check 17 strip343Cell1 strip343Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (49/120), (229/560), 0, 0, (633458537/312500000), (562500000000000000000/23649118716647211779411), 2⟩, ⟨7, (229/560), (43/105), 0, 0, (10137602037/5000000000), (4000000000000000000000/212889642784516036164777), 2⟩],
   [⟨7, (49/120), (43/105), (1/2), (4933786979/10000000000), (10137602037/5000000000), (56500000000000000000000/212889642784516036164777), 3⟩],
   (11103460314414669/15268007843112500)⟩

theorem checked2 : input2.check 17 strip343Cell2 strip343Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip343Box0.domain 17)
  | 0 => some ⟨strip343Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip343Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip343Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip343Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip343
