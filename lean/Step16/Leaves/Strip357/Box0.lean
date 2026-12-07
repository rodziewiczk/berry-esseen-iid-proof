module

public import Step16.CountPlacement.Strip357

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip357

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (17/40), (179/420), 0, (1840683/2000000000), (9890442947/5000000000), (-43000000000/103849650933), 3⟩],
   [⟨6, (17/40), (179/420), (1/2), (518608557/1000000000), (9890442947/5000000000), (-16750000000/103849650933), 2⟩],
   (-1038161237244660446147653088114291997/2217866242289468165468750000000000000)⟩

theorem checked0 : input0.check 16 strip357Cell0 strip357Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (17/40), (179/420), (-1/2), (-5088471901/10000000000), (9890442947/5000000000), (-16750000000/103849650933), 2⟩],
   [⟨7, (17/40), (179/420), 0, (3446623/2000000000), (9890442947/5000000000), (19000000000000000000000/207699301908051924825477), 2⟩],
   (638320000000/1932881123353)⟩

theorem checked1 : input1.check 16 strip357Cell1 strip357Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (17/40), (179/420), 0, (3446623/2000000000), (9890442947/5000000000), (19000000000000000000000/207699301908051924825477), 2⟩],
   [⟨7, (17/40), (179/420), (1/2), (1000447241/2000000000), (9890442947/5000000000), (71500000000000000000000/207699301908051924825477), 3⟩],
   (810899942697257139/1208050702095625000)⟩

theorem checked2 : input2.check 16 strip357Cell2 strip357Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip357Box0.domain 16)
  | 0 => some ⟨strip357Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip357Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip357Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip357Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip357
