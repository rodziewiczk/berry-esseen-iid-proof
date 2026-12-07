module

public import Seventeen.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip265

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (53/168), (19/60), (-1/2), (-4780187573/10000000000), (1917970571/1000000000), (-3312500000000000000000/7192389640649284537389), 3⟩],
   [⟨5, (53/168), (19/60), 0, (29393669/10000000000), (1917970571/1000000000), (-1437500000000000000000/7192389640649284537389), 2⟩],
   (-2732692642962328987544387290823954882379/4331512069814400853812500000000000000000)⟩

theorem checked0 : input0.check 17 strip265Cell0 strip265Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (53/168), (19/60), 0, (29393669/10000000000), (1917970571/1000000000), (-1437500000000000000000/7192389640649284537389), 2⟩],
   [⟨5, (53/168), (19/60), (1/4), (509090731/2000000000), (1917970571/1000000000), (-500000000000000000000/7192389640649284537389), 2⟩],
   (-6959479717609047239019921/10761520670346337525000000)⟩

theorem checked1 : input1.check 17 strip265Cell1 strip265Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip265Box0.domain 17)
  | 0 => some ⟨strip265Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip265Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip265Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip265
