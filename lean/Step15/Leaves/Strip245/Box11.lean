module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input57 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), (-1/4), (-1452906333/10000000000), (3524983717/2000000000), (781250000000000000000/3855450940866584492013), 3⟩],
   (215433000000/270445154483)⟩

theorem checked57 : input57.check 15 strip245Cell57 strip245Box11.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(45/64),
   [2],
   [⟨5, (7/24), (41/140), (-1/4), (-1452906333/10000000000), (3524983717/2000000000), (781250000000000000000/3855450940866584492013), 3⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (359055000000/270445154483)⟩

theorem checked58 : input58.check 15 strip245Cell58 strip245Box11.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   [⟨5, (7/24), (41/140), (1/2), (6204016797/10000000000), (3524983717/2000000000), (2421875000000000000000/3855450940866584492013), 4⟩],
   (53163915723938351511/33805644310375000000)⟩

theorem checked59 : input59.check 15 strip245Cell59 strip245Box11.domain := by decide +kernel

def lookup11 : ℕ → Option (CertifiedRectangle strip245Box11.domain 15)
  | 57 => some ⟨strip245Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip245Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip245Cell59, input59.certify checked59⟩
  | _ => none

theorem covers11 : strip245Box11.checkLeaves lookup11 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
