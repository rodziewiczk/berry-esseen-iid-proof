module

public import Eighteen.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip325

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (65/168), (163/420), 0, (131747193/10000000000), (20675086063/10000000000), (-11500000000000000000000/24120933735606692184249), 3⟩],
   [⟨6, (65/168), (163/420), (1/2), (2638349607/5000000000), (20675086063/10000000000), (-17000000000000000000000/72362801206820076552747), 2⟩],
   (-408961719077819878272836902739553/549940590592546455078125000000000)⟩

theorem checked0 : input0.check 18 strip325Cell0 strip325Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (65/168), (163/420), (-1/2), (-5122435727/10000000000), (20675086063/10000000000), (-17000000000000000000000/72362801206820076552747), 2⟩],
   [⟨7, (65/168), (31/80), 0, 0, (2066927067/1000000000), (1562500000000000000/129182941696915551401), 2⟩, ⟨7, (31/80), (163/420), 0, 0, (20675086063/10000000000), (12500000000000000000/1809070030542159375837), 2⟩],
   (80428320000/1304297258849)⟩

theorem checked1 : input1.check 18 strip325Cell1 strip325Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (65/168), (31/80), 0, 0, (2066927067/1000000000), (1562500000000000000/129182941696915551401), 2⟩, ⟨7, (31/80), (163/420), 0, 0, (20675086063/10000000000), (12500000000000000000/1809070030542159375837), 2⟩],
   [⟨7, (65/168), (163/420), (1/2), (4933404649/10000000000), (20675086063/10000000000), (150000000000000000000/603023343514053125279), 3⟩],
   (51176672391439728504/63686389592236328125)⟩

theorem checked2 : input2.check 18 strip325Cell2 strip325Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip325Box0.domain 18)
  | 0 => some ⟨strip325Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip325Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip325Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip325Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip325
