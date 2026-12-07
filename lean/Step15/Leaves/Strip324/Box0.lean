module

public import Step15.CountPlacement.Strip324

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip324

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (27/70), (65/168), 0, (12922059/2500000000), (377260759/200000000), (-11250000000000000000000/26408253124853863800859), 3⟩],
   [⟨5, (27/70), (65/168), (1/2), (2600908243/5000000000), (377260759/200000000), (-4250000000000000000000/26408253124853863800859), 2⟩],
   (-27601541213867600195675717551317785025827436791/47357898643246268203125000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip324Cell0 strip324Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip324Box0.domain 15)
  | 0 => some ⟨strip324Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip324Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip324
