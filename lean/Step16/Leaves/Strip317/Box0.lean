module

public import Step16.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip317

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [(-1/4), (10339/8192)],
   [⟨5, (317/840), (53/140), 0, (156246709/5000000000), (9700620641/5000000000), (-231250000/424402153), 3⟩],
   [⟨5, (317/840), (53/140), (1/2), (5474816897/10000000000), (9700620641/5000000000), (-121875000/424402153), 2⟩],
   (-2329896485938791613462160313214345708607/2761637222359638438727500000000000000000)⟩

theorem checked0 : input0.check 16 strip317Cell0 strip317Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (317/840), (53/140), (-1/2), (-158573723/312500000), (9700620641/5000000000), (-121875000/424402153), 2⟩],
   [⟨6, (317/840), (127/336), 0, 0, (9697632493/5000000000), (-1250000000/50912570583), 2⟩, ⟨6, (127/336), (53/140), 0, 0, (9700620641/5000000000), (-12500000/424402153), 2⟩],
   (-67637457824000000000/1104654888943855375491)⟩

theorem checked1 : input1.check 16 strip317Cell1 strip317Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (317/840), (127/336), 0, 0, (9697632493/5000000000), (-1250000000/50912570583), 2⟩, ⟨6, (127/336), (53/140), 0, 0, (9700620641/5000000000), (-12500000/424402153), 2⟩],
   [⟨6, (317/840), (53/140), (1/2), (2482836227/5000000000), (9700620641/5000000000), (31000000000000000000000/135808688988033952172247), 3⟩],
   (18599700739552234911/57402935858713000000)⟩

theorem checked2 : input2.check 16 strip317Cell2 strip317Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip317Box0.domain 16)
  | 0 => some ⟨strip317Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip317Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip317Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip317Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip317
