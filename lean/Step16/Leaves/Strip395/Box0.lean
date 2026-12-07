module

public import Step16.CountPlacement.Strip395

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip395

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (79/168), (113/240), 0, 0, (9982971613/5000000000), (-2000000000/7487228709), 2⟩, ⟨7, (113/240), (33/70), 0, 0, (249591503/125000000), (-9500000000/34942810413), 2⟩],
   [⟨7, (79/168), (33/70), (1/2), (5077945501/10000000000), (249591503/125000000), (-250000000/11647603471), 2⟩],
   (-161143369533484641017984936907543976393/4310685029466097788337500000000000000000)⟩

theorem checked0 : input0.check 16 strip395Cell0 strip395Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨8, (79/168), (33/70), (-1/2), (-2457456261/5000000000), (249591503/125000000), (-250000000/11647603471), 2⟩],
   [⟨8, (79/168), (33/70), 0, (69119049/2500000000), (249591503/125000000), (1600000000000000000000/6988562084001747140521), 3⟩],
   (13429685982860384013/27763185266875000000)⟩

theorem checked1 : input1.check 16 strip395Cell1 strip395Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip395Box0.domain 16)
  | 0 => some ⟨strip395Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip395Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip395Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip395
