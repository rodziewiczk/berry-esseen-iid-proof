module

public import Seventeen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip225

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (15/56), (113/420), (-1/2), (-2154404779/5000000000), (18284520671/10000000000), (-20500000000000000000000/34906812186694833428463), 3⟩],
   [⟨4, (15/56), (113/420), 0, (163271063/5000000000), (18284520671/10000000000), (-120500000000000000000000/383974934053643167713093), 2⟩],
   (-241152645737228869632383928071169422463/227161687166545742218750000000000000000)⟩

theorem checked0 : input0.check 17 strip225Cell0 strip225Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (15/56), (113/420), 0, (163271063/5000000000), (18284520671/10000000000), (-120500000000000000000000/383974934053643167713093), 2⟩],
   [⟨4, (15/56), (113/420), (1/8), (389728801/2500000000), (18284520671/10000000000), (-94250000000000000000000/383974934053643167713093), 2⟩],
   (-6244803699540000000/7269173989329463751)⟩

theorem checked1 : input1.check 17 strip225Cell1 strip225Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (15/56), (113/420), (1/8), (389728801/2500000000), (18284520671/10000000000), (-94250000000000000000000/383974934053643167713093), 2⟩],
   [⟨4, (15/56), (113/420), (3/16), (1091631197/5000000000), (18284520671/10000000000), (-7375000000000000000000/34906812186694833428463), 2⟩],
   (-132723793251875000/177296926569011311)⟩

theorem checked2 : input2.check 17 strip225Cell2 strip225Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-13/16), (-963096929/1250000000), (18284520671/10000000000), (-7375000000000000000000/34906812186694833428463), 2⟩],
   [⟨5, (15/56), (113/420), (-3/4), (-704365357/1000000000), (18284520671/10000000000), (-68000000000000000000000/383974934053643167713093), 2⟩],
   (-2077260719356064890221355831/2907669595731785500400000000)⟩

theorem checked3 : input3.check 17 strip225Cell3 strip225Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip225Box0.domain 17)
  | 0 => some ⟨strip225Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip225Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip225Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip225Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip225Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip225
