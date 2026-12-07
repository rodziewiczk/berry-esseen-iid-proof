module

public import Step15.CountPlacement.Strip401

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip401

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (401/840), (67/140), (-1/2), (-1258275069/2500000000), (19347124451/10000000000), (-625000000000000000000/1781971988533731754123), 3⟩],
   [⟨7, (401/840), (803/1680), 0, 0, (773844871/400000000), (-11875000000000000000000/135422852419065000025187), 2⟩, ⟨7, (803/1680), (67/140), 0, 0, (19347124451/10000000000), (-3125000000000000000000/33857467782140903328337), 2⟩],
   (-5282357855039008260625510309191111/20927426442710922031250000000000000)⟩

theorem checked0 : input0.check 15 strip401Cell0 strip401Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (401/840), (803/1680), 0, 0, (773844871/400000000), (-11875000000000000000000/135422852419065000025187), 2⟩, ⟨7, (803/1680), (67/140), 0, 0, (19347124451/10000000000), (-3125000000000000000000/33857467782140903328337), 2⟩],
   [⟨7, (401/840), (67/140), (1/2), (5007549417/10000000000), (19347124451/10000000000), (78125000000000000000/470242608179546752011), 2⟩],
   (2896888051491366807/6244984982822968750)⟩

theorem checked1 : input1.check 15 strip401Cell1 strip401Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip401Box0.domain 15)
  | 0 => some ⟨strip401Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip401Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip401Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip401
