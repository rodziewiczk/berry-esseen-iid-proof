module

public import Step16.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip294

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (7/20), (59/168), (-1/2), (-588765107/1250000000), (9546847137/5000000000), (-3671875000/6265118433), 3⟩],
   [⟨5, (7/20), (589/1680), 0, 0, (9543127729/5000000000), (-4000000000/12525355143), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (9546847137/5000000000), (-2031250000/6265118433), 2⟩],
   (-6371554547314587610463425510090442697/6527990900014166204375000000000000000)⟩

theorem checked0 : input0.check 16 strip294Cell0 strip294Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [(-1/4), (10753/8192)],
   [⟨5, (7/20), (589/1680), 0, 0, (9543127729/5000000000), (-4000000000/12525355143), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (9546847137/5000000000), (-2031250000/6265118433), 2⟩],
   [⟨5, (7/20), (59/168), (1/2), (5079504267/10000000000), (9546847137/5000000000), (-390625000/6265118433), 2⟩],
   (-10576467384154457067126/17575360115422755165625)⟩

theorem checked1 : input1.check 16 strip294Cell1 strip294Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip294Box0.domain 16)
  | 0 => some ⟨strip294Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip294Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip294Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip294
