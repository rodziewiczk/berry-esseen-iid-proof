module

public import Step16.CountPlacement.Strip343

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip343

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (49/120), (43/105), (-1/2), (-492052039/1000000000), (19669837171/10000000000), (-13812500000/25816661283), 3⟩],
   [⟨6, (49/120), (1373/3360), 0, 0, (19663232579/10000000000), (-1765625000/6451998189), 2⟩, ⟨6, (1373/3360), (229/560), 0, 0, (19665441563/10000000000), (-50000000/181129067), 2⟩, ⟨6, (229/560), (275/672), 0, 0, (19667643093/10000000000), (-28750000000/103255126233), 2⟩, ⟨6, (275/672), (43/105), 0, 0, (19669837171/10000000000), (-7250000000/25816661283), 2⟩],
   (-432319600577403801266253081263551/518549984207418299560546875000000)⟩

theorem checked0 : input0.check 16 strip343Cell0 strip343Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (49/120), (1373/3360), 0, 0, (19663232579/10000000000), (-1765625000/6451998189), 2⟩, ⟨6, (1373/3360), (229/560), 0, 0, (19665441563/10000000000), (-50000000/181129067), 2⟩, ⟨6, (229/560), (275/672), 0, 0, (19667643093/10000000000), (-28750000000/103255126233), 2⟩, ⟨6, (275/672), (43/105), 0, 0, (19669837171/10000000000), (-7250000000/25816661283), 2⟩],
   [⟨6, (49/120), (43/105), (1/2), (4985182951/10000000000), (19669837171/10000000000), (-687500000/25816661283), 2⟩],
   (-362909069000000000/6938337068691045493)⟩

theorem checked1 : input1.check 16 strip343Cell1 strip343Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨7, (49/120), (43/105), (-1/2), (-98872003/200000000), (19669837171/10000000000), (-687500000/25816661283), 2⟩],
   [⟨7, (49/120), (43/105), 0, (285824891/10000000000), (19669837171/10000000000), (94000000000000000000000/413066580612103266645153), 3⟩],
   (1999439187418465731/2671901372544687500)⟩

theorem checked2 : input2.check 16 strip343Cell2 strip343Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip343Box0.domain 16)
  | 0 => some ⟨strip343Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip343Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip343Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip343Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip343
