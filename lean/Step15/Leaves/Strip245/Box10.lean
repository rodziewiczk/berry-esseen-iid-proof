module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input55 : CountLeafInput :=
  ⟨(45/64),
   [(5/4)],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   (71811000000/270445154483)⟩

theorem checked55 : input55.check 15 strip245Cell55 strip245Box10.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(45/64),
   [(7/4)],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (2638875160116736677/6761128862075000000)⟩

theorem checked56 : input56.check 15 strip245Cell56 strip245Box10.domain := by decide +kernel

def lookup10 : ℕ → Option (CertifiedRectangle strip245Box10.domain 15)
  | 55 => some ⟨strip245Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip245Cell56, input56.certify checked56⟩
  | _ => none

theorem covers10 : strip245Box10.checkLeaves lookup10 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
