module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨4, (7/24), (41/140), (-1/2), (-2293066569/5000000000), (3524983717/2000000000), (-6250000000000000000000/12337443008058796518009), 3⟩],
   [⟨4, (7/24), (41/140), (-1/4), (-56734757/250000000), (3524983717/2000000000), (-1500000000000000000000/4112481002686265506003), 3⟩],
   (-27784065580940629065290685127876493/25629855367574408750000000000000000)⟩

theorem checked0 : input0.check 15 strip245Cell0 strip245Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), (-1/4), (-56734757/250000000), (3524983717/2000000000), (-1500000000000000000000/4112481002686265506003), 3⟩],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   (-678472271250000000/1004690330408916823)⟩

theorem checked1 : input1.check 15 strip245Cell1 strip245Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/16), (396188637/5000000000), (3524983717/2000000000), (-2312500000000000000000/12337443008058796518009), 2⟩],
   (-1208180052272475315577/1794089875730208612500)⟩

theorem checked2 : input2.check 15 strip245Cell2 strip245Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip245Box0.domain 15)
  | 0 => some ⟨strip245Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip245Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip245Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip245Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
