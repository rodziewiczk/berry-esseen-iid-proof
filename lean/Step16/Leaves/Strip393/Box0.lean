module

public import Step16.CountPlacement.Strip393

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip393

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (131/280), (787/1680), 0, 0, (1996015021/1000000000), (-1625000000/6549424287), 2⟩, ⟨7, (787/1680), (197/420), 0, 0, (998082061/500000000), (-414062500/1637478381), 2⟩],
   [⟨7, (131/280), (197/420), (1/2), (1262911181/2500000000), (998082061/500000000), (-3906250/1637478381), 2⟩],
   (223412000000/9739312806073)⟩

theorem checked0 : input0.check 16 strip393Cell0 strip393Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨8, (131/280), (197/420), (-1/2), (-4892654359/10000000000), (998082061/500000000), (-3906250/1637478381), 2⟩],
   [⟨8, (131/280), (197/420), 0, (979633/31250000), (998082061/500000000), (20800000000000000000000/83838893124020959723281), 3⟩],
   (24018419888642052349/48696564030365000000)⟩

theorem checked1 : input1.check 16 strip393Cell1 strip393Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip393Box0.domain 16)
  | 0 => some ⟨strip393Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip393Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip393Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip393
