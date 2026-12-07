module

public import Step16.CountPlacement.Strip371

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip371

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (53/120), (31/70), (-1/2), (-5113407063/10000000000), (9934479229/5000000000), (-5125000000/17385338649), 2⟩],
   [⟨7, (53/120), (99/224), 0, 0, (19864817377/10000000000), (-156250000/4345428801), 2⟩, ⟨7, (99/224), (743/1680), 0, 0, (19866204967/10000000000), (-4000000000/104297576061), 2⟩, ⟨7, (743/1680), (1487/3360), 0, 0, (19867585327/10000000000), (-4250000000/104304822951), 2⟩, ⟨7, (1487/3360), (31/70), 0, 0, (9934479229/5000000000), (-250000000/5795112883), 2⟩],
   (-343757908729380588189145669320799/3303937627774231757812500000000000)⟩

theorem checked0 : input0.check 16 strip371Cell0 strip371Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (53/120), (99/224), 0, 0, (19864817377/10000000000), (-156250000/4345428801), 2⟩, ⟨7, (99/224), (743/1680), 0, 0, (19866204967/10000000000), (-4000000000/104297576061), 2⟩, ⟨7, (743/1680), (1487/3360), 0, 0, (19867585327/10000000000), (-4250000000/104304822951), 2⟩, ⟨7, (1487/3360), (31/70), 0, 0, (9934479229/5000000000), (-250000000/5795112883), 2⟩],
   [⟨7, (53/120), (31/70), (1/2), (4926409389/10000000000), (9934479229/5000000000), (5800000000000000000000/27816541844006954135461), 3⟩],
   (82661126569118244/137763698207328125)⟩

theorem checked1 : input1.check 16 strip371Cell1 strip371Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip371Box0.domain 16)
  | 0 => some ⟨strip371Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip371Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip371Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip371
