module

public import Step16.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip287

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (41/120), (12/35), (-1/2), (-4798947041/10000000000), (1898656883/1000000000), (-5750000000/11075498483), 3⟩],
   [⟨5, (41/120), (115/336), 0, 0, (18978669851/10000000000), (-12500000000/49819008351), 2⟩, ⟨5, (115/336), (12/35), 0, 0, (1898656883/1000000000), (-8500000000/33226495449), 2⟩],
   (-34147271845830444510315996642798387433/44684505757589971275000000000000000000)⟩

theorem checked0 : input0.check 16 strip287Cell0 strip287Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (41/120), (115/336), 0, 0, (18978669851/10000000000), (-12500000000/49819008351), 2⟩, ⟨5, (115/336), (12/35), 0, 0, (1898656883/1000000000), (-8500000000/33226495449), 2⟩],
   [⟨5, (41/120), (12/35), (1/4), (2479744439/10000000000), (1898656883/1000000000), (-1375000000/11075498483), 2⟩],
   (-1840073301902411149171/2978967050505998085000)⟩

theorem checked1 : input1.check 16 strip287Cell1 strip287Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip287Box0.domain 16)
  | 0 => some ⟨strip287Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip287Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip287Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip287
