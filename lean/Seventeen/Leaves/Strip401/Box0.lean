module

public import Seventeen.CountPlacement.Strip401

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip401

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (401/840), (67/140), (-1/2), (-5071640033/10000000000), (20596586799/10000000000), (-11125000000000000000000/36044026891674214059647), 2⟩],
   [⟨8, (401/840), (803/1680), 0, 0, (2059551937/1000000000), (-26375000000000000000000/432505906739552051165991), 2⟩, ⟨8, (803/1680), (67/140), 0, 0, (20596586799/10000000000), (-125000000000000000000/1897054046930221792613), 2⟩],
   (-417308138149701908955818117534259521/2291851106911445469212500000000000000)⟩

theorem checked0 : input0.check 17 strip401Cell0 strip401Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (401/840), (803/1680), 0, 0, (2059551937/1000000000), (-26375000000000000000000/432505906739552051165991), 2⟩, ⟨8, (803/1680), (67/140), 0, 0, (20596586799/10000000000), (-125000000000000000000/1897054046930221792613), 2⟩],
   [⟨8, (401/840), (67/140), (1/2), (2483792509/5000000000), (20596586799/10000000000), (4250000000000000000000/24029351265932260576713), 2⟩],
   (19684821560556708297/43964694279073700000)⟩

theorem checked1 : input1.check 17 strip401Cell1 strip401Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip401Box0.domain 17)
  | 0 => some ⟨strip401Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip401Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip401Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip401
