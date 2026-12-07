module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input62 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (359055000000/270445154483)⟩

theorem checked62 : input62.check 15 strip245Cell62 strip245Box13.domain := by decide +kernel

def input63 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   [⟨5, (7/24), (41/140), (1/2), (6204016797/10000000000), (3524983717/2000000000), (2421875000000000000000/3855450940866584492013), 4⟩],
   (4689754201734049809/3380564431037500000)⟩

theorem checked63 : input63.check 15 strip245Cell63 strip245Box13.domain := by decide +kernel

def lookup13 : ℕ → Option (CertifiedRectangle strip245Box13.domain 15)
  | 62 => some ⟨strip245Cell62, input62.certify checked62⟩
  | 63 => some ⟨strip245Cell63, input63.certify checked63⟩
  | _ => none

theorem covers13 : strip245Box13.checkLeaves lookup13 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
