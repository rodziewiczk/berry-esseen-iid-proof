module

public import Step15.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip321

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (107/280), (23/60), (-1/2), (-312483587/625000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   [⟨6, (107/280), (23/60), 0, (5129903/312500000), (75321533/40000000), (78125000000000000000/588449476603310644881), 2⟩],
   (8377950000000/17989404427889)⟩

theorem checked5 : input5.check 15 strip321Cell5 strip321Box3.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (107/280), (23/60), 0, (5129903/312500000), (75321533/40000000), (78125000000000000000/588449476603310644881), 2⟩],
   [⟨6, (107/280), (23/60), (1/2), (642989629/1250000000), (75321533/40000000), (78125000000000000000/196149825534436881627), 3⟩],
   (182749729865259107733/224867555348612500000)⟩

theorem checked6 : input6.check 15 strip321Cell6 strip321Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip321Box3.domain 15)
  | 5 => some ⟨strip321Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip321Cell6, input6.certify checked6⟩
  | _ => none

theorem covers3 : strip321Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip321
