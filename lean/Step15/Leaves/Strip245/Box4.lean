module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/4), (2682001361/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   (-211659463544166513613362830420146211/875806382504480562500000000000000000)⟩

theorem checked15 : input15.check 15 strip245Cell15 strip245Box4.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (7/24), (41/140), (1/4), (2682001361/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/2), (5223222277/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   (71811000000/270445154483)⟩

theorem checked16 : input16.check 15 strip245Cell16 strip245Box4.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (6536057421459218607/16902822155187500000)⟩

theorem checked17 : input17.check 15 strip245Cell17 strip245Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip245Box4.domain 15)
  | 15 => some ⟨strip245Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip245Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip245Cell17, input17.certify checked17⟩
  | _ => none

theorem covers4 : strip245Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
