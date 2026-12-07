module

public import Eighteen.CountPlacement.Strip371

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip371

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (53/120), (31/70), (-1/2), (-2571298129/5000000000), (5268553223/2500000000), (-5500000000000000000000/24586581703863289054077), 2⟩],
   [⟨8, (53/120), (743/1680), 0, 0, (21071292373/10000000000), (1562500000000000000/83806276487402832853), 2⟩, ⟨8, (743/1680), (1487/3360), 0, 0, (10536378233/5000000000), (7421875000000000000/460966547712350042209), 2⟩, ⟨8, (1487/3360), (31/70), 0, 0, (5268553223/2500000000), (5000000000000000000/368798725632282474529), 2⟩],
   (718110000000/8816876685269)⟩

theorem checked0 : input0.check 18 strip371Cell0 strip371Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (53/120), (743/1680), 0, 0, (21071292373/10000000000), (1562500000000000000/83806276487402832853), 2⟩, ⟨8, (743/1680), (1487/3360), 0, 0, (10536378233/5000000000), (7421875000000000000/460966547712350042209), 2⟩, ⟨8, (1487/3360), (31/70), 0, 0, (5268553223/2500000000), (5000000000000000000/368798725632282474529), 2⟩],
   [⟨8, (53/120), (31/70), (1/2), (981962283/2000000000), (5268553223/2500000000), (92500000000000000000/368798725632282474529), 3⟩],
   (61490298826768293/106227429943000000)⟩

theorem checked1 : input1.check 18 strip371Cell1 strip371Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip371Box0.domain 18)
  | 0 => some ⟨strip371Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip371Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip371Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip371
