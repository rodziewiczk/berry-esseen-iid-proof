module

public import Step16.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip277

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (277/840), (139/420), (-1/2), (-2435545083/5000000000), (9411119009/5000000000), (-2609375000/6176046849), 3⟩],
   [⟨5, (277/840), (37/112), 0, 0, (2351708427/1250000000), (-5000000000/32923917971), 2⟩, ⟨5, (37/112), (139/420), 0, 0, (9411119009/5000000000), (-968750000/6176046849), 2⟩],
   (-273389808481729493976295241208367361645887461/456286863381143245029296875000000000000000000)⟩

theorem checked0 : input0.check 16 strip277Cell0 strip277Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip277Box0.domain 16)
  | 0 => some ⟨strip277Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip277Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip277
