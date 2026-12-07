module

public import Step16.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip301

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (43/120), (151/420), (-1/2), (-4590424089/10000000000), (1919443419/1000000000), (-65750000000/100770779487), 4⟩],
   [⟨5, (43/120), (151/420), 0, (11336869/2500000000), (1919443419/1000000000), (-39500000000/100770779487), 3⟩],
   (-409638607431690258302256759662073/351005392888782230000000000000000)⟩

theorem checked0 : input0.check 16 strip301Cell0 strip301Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (43/120), (151/420), 0, (11336869/2500000000), (1919443419/1000000000), (-39500000000/100770779487), 3⟩],
   [⟨5, (43/120), (151/420), (1/4), (639422511/2500000000), (1919443419/1000000000), (-26375000000/100770779487), 2⟩],
   (-2079093203784000000/2702741525243623171)⟩

theorem checked1 : input1.check 16 strip301Cell1 strip301Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (43/120), (151/420), (1/4), (639422511/2500000000), (1919443419/1000000000), (-26375000000/100770779487), 2⟩],
   [⟨5, (43/120), (151/420), (1/2), (2578514413/5000000000), (1919443419/1000000000), (-13250000000/100770779487), 2⟩],
   (-369891727760278147318479/614259437555368902500000)⟩

theorem checked2 : input2.check 16 strip301Cell2 strip301Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip301Box0.domain 16)
  | 0 => some ⟨strip301Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip301Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip301Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip301Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip301
