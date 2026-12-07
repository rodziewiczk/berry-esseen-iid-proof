module

public import Step16.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip317

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (317/840), (127/336), 0, 0, (9697632493/5000000000), (-1250000000/50912570583), 2⟩, ⟨6, (127/336), (53/140), 0, 0, (9700620641/5000000000), (-12500000/424402153), 2⟩],
   [⟨6, (317/840), (53/140), (1/2), (2482836227/5000000000), (9700620641/5000000000), (31000000000000000000000/135808688988033952172247), 3⟩],
   (46437780000000/57402935858713)⟩

theorem checked3 : input3.check 16 strip317Cell3 strip317Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨7, (317/840), (53/140), (-1/2), (-133287393/312500000), (9700620641/5000000000), (31000000000000000000000/135808688988033952172247), 3⟩],
   [⟨7, (317/840), (53/140), 0, (243403169/2000000000), (9700620641/5000000000), (22000000000000000000000/45269562996011317390749), 3⟩],
   (4751706644098736049/5740293585871300000)⟩

theorem checked4 : input4.check 16 strip317Cell4 strip317Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip317Box1.domain 16)
  | 3 => some ⟨strip317Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip317Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip317Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip317
