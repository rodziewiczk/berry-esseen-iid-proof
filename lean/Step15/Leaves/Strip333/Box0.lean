module

public import Step15.CountPlacement.Strip333

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip333

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨5, (111/280), (167/420), 0, (198698043/10000000000), (9477304613/5000000000), (-22500000000000000000000/44227421520600581542531), 3⟩],
   [⟨5, (111/280), (167/420), (1/2), (672713973/1250000000), (9477304613/5000000000), (-32500000000000000000000/132682264561801744627593), 2⟩],
   (-46826766233135523993750766363037937651/65996882303540135779000000000000000000)⟩

theorem checked0 : input0.check 15 strip333Cell0 strip333Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (111/280), (167/420), (-1/2), (-5083733559/10000000000), (9477304613/5000000000), (-32500000000000000000000/132682264561801744627593), 2⟩],
   [⟨6, (111/280), (667/1680), 0, 0, (18949771933/10000000000), (48828125000000000000/2072631305145705073371), 2⟩, ⟨6, (667/1680), (167/420), 0, 0, (9477304613/5000000000), (39062500000000000000/2073160384202295101007), 2⟩],
   (-2935848720142673674311/4881426205883146137500)⟩

theorem checked1 : input1.check 15 strip333Cell1 strip333Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip333Box0.domain 15)
  | 0 => some ⟨strip333Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip333Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip333Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip333
