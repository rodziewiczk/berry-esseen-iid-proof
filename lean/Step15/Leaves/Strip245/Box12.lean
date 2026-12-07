module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input60 : CountLeafInput :=
  ⟨(45/64),
   [(7/4)],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (359055000000/270445154483)⟩

theorem checked60 : input60.check 15 strip245Cell60 strip245Box12.domain := by decide +kernel

def input61 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   [⟨5, (7/24), (41/140), (1/2), (6204016797/10000000000), (3524983717/2000000000), (2421875000000000000000/3855450940866584492013), 4⟩],
   (7404757195635459/4971418280937500)⟩

theorem checked61 : input61.check 15 strip245Cell61 strip245Box12.domain := by decide +kernel

def lookup12 : ℕ → Option (CertifiedRectangle strip245Box12.domain 15)
  | 60 => some ⟨strip245Cell60, input60.certify checked60⟩
  | 61 => some ⟨strip245Cell61, input61.certify checked61⟩
  | _ => none

theorem covers12 : strip245Box12.checkLeaves lookup12 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
