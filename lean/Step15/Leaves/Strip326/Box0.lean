module

public import Step15.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip326

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (163/420), (109/280), 0, (1994053/250000000), (4721053381/2500000000), (-11750000000000000000000/26437898930099172129257), 3⟩],
   [⟨5, (163/420), (109/280), (1/2), (2618439933/5000000000), (4721053381/2500000000), (-4750000000000000000000/26437898930099172129257), 2⟩],
   (-3833627050196791169952422723565941404700592032289009/6557639062459022968531250000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip326Cell0 strip326Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip326Box0.domain 15)
  | 0 => some ⟨strip326Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip326Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip326
