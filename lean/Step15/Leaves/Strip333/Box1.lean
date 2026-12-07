module

public import Step15.CountPlacement.Strip333

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip333

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (111/280), (167/420), (-1/2), (-5083733559/10000000000), (9477304613/5000000000), (-32500000000000000000000/132682264561801744627593), 2⟩],
   [⟨6, (111/280), (667/1680), 0, 0, (18949771933/10000000000), (48828125000000000000/2072631305145705073371), 2⟩, ⟨6, (667/1680), (167/420), 0, 0, (9477304613/5000000000), (39062500000000000000/2073160384202295101007), 2⟩],
   (349081250000/3823360526323)⟩

theorem checked2 : input2.check 15 strip333Cell2 strip333Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (111/280), (667/1680), 0, 0, (18949771933/10000000000), (48828125000000000000/2072631305145705073371), 2⟩, ⟨6, (667/1680), (167/420), 0, 0, (9477304613/5000000000), (39062500000000000000/2073160384202295101007), 2⟩],
   [⟨6, (111/280), (167/420), (1/2), (2494031851/5000000000), (9477304613/5000000000), (195312500000000000000/691053461400765033669), 3⟩],
   (6610508387617638847/19116802631615000000)⟩

theorem checked3 : input3.check 15 strip333Cell3 strip333Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip333Box1.domain 15)
  | 2 => some ⟨strip333Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip333Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip333Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip333
