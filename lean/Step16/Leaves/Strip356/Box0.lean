module

public import Step16.CountPlacement.Strip356

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip356

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (89/210), (713/1680), 0, 0, (19770092969/10000000000), (-20750000000/51896494041), 2⟩, ⟨6, (713/1680), (17/40), 0, 0, (9886859967/5000000000), (-2000000000/4943429983), 2⟩],
   [⟨6, (89/210), (17/40), (1/2), (1033457679/2000000000), (9886859967/5000000000), (-750000000/4943429983), 2⟩],
   (-326228265248581483955960442251646375869/744168751297693712375000000000000000000)⟩

theorem checked0 : input0.check 16 strip356Cell0 strip356Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (89/210), (17/40), (-1/2), (-635295889/1250000000), (9886859967/5000000000), (-750000000/4943429983), 2⟩],
   [⟨7, (89/210), (17/40), 0, (31852367/10000000000), (9886859967/5000000000), (62500000000000000000/617928748000154482187), 2⟩],
   (4817321250000/13304047271779)⟩

theorem checked1 : input1.check 16 strip356Cell1 strip356Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (89/210), (17/40), 0, (31852367/10000000000), (9886859967/5000000000), (62500000000000000000/617928748000154482187), 2⟩],
   [⟨7, (89/210), (17/40), (1/2), (2506276589/5000000000), (9886859967/5000000000), (218750000000000000000/617928748000154482187), 3⟩],
   (1440574968228371609697/2128647563484640000000)⟩

theorem checked2 : input2.check 16 strip356Cell2 strip356Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip356Box0.domain 16)
  | 0 => some ⟨strip356Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip356Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip356Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip356Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip356
