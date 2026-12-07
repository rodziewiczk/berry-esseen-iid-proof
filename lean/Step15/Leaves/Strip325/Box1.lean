module

public import Step15.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip325

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(17/16),
   [(-1/4), (5273/4096)],
   [⟨5, (65/168), (163/420), 0, (65400299/10000000000), (754947401/400000000), (-28750000000000000000000/66057897575393017991291), 3⟩],
   [⟨5, (65/168), (163/420), (1/2), (208760029/400000000), (754947401/400000000), (-11250000000000000000000/66057897575393017991291), 2⟩],
   (-73014430045455624418010181002173080123/148521195818200938362500000000000000000)⟩

theorem checked1 : input1.check 15 strip325Cell1 strip325Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (65/168), (163/420), (-1/2), (-629741837/1250000000), (754947401/400000000), (-11250000000000000000000/66057897575393017991291), 2⟩],
   [⟨6, (65/168), (163/420), 0, (17330137/2000000000), (754947401/400000000), (390625000000000000000/4128618599310344736177), 2⟩],
   (442355760000/1304297258849)⟩

theorem checked2 : input2.check 15 strip325Cell2 strip325Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (65/168), (163/420), 0, (17330137/2000000000), (754947401/400000000), (390625000000000000000/4128618599310344736177), 2⟩],
   [⟨6, (65/168), (163/420), (1/2), (5080496161/10000000000), (754947401/400000000), (1484375000000000000000/4128618599310344736177), 3⟩],
   (142254684144833107239/407592893390312500000)⟩

theorem checked3 : input3.check 15 strip325Cell3 strip325Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip325Box1.domain 15)
  | 1 => some ⟨strip325Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip325Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip325Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip325Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip325
