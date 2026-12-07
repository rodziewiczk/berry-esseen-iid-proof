module

public import Step15.CountPlacement.Strip400

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip400

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (10/21), (401/840), (-1/2), (-314921369/625000000), (773803663/400000000), (-23125000000000000000000/67707820502703506430767), 2⟩],
   [⟨7, (10/21), (267/560), 0, 0, (9672016923/5000000000), (-5312500000000000000000/67704118457350267622919), 2⟩, ⟨7, (267/560), (401/840), 0, 0, (773803663/400000000), (-5625000000000000000000/67707820502703506430767), 2⟩],
   (-340550581134439428607872072505570553937/1518609779168816105750000000000000000000)⟩

theorem checked0 : input0.check 15 strip400Cell0 strip400Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (10/21), (267/560), 0, 0, (9672016923/5000000000), (-5312500000000000000000/67704118457350267622919), 2⟩, ⟨7, (267/560), (401/840), 0, 0, (773803663/400000000), (-5625000000000000000000/67707820502703506430767), 2⟩],
   [⟨7, (10/21), (401/840), (1/2), (1250795551/2500000000), (773803663/400000000), (742187500000000000000/4231738782267276889161), 2⟩],
   (515111431971148610661/1098752126560000000000)⟩

theorem checked1 : input1.check 15 strip400Cell1 strip400Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip400Box0.domain 15)
  | 0 => some ⟨strip400Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip400Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip400Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip400
