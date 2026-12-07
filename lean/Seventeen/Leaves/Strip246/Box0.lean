module

public import Seventeen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip246

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (41/140), (247/840), (-13/16), (-7760344277/10000000000), (2348177979/1250000000), (-17037500000000000000000/39449390041422382859607), 3⟩],
   [⟨5, (41/140), (247/840), (-3/4), (-7176100041/10000000000), (2348177979/1250000000), (-15725000000000000000000/39449390041422382859607), 3⟩],
   (-5305841026264251727174971261248125977/4023412178188191552500000000000000000)⟩

theorem checked0 : input0.check 17 strip246Cell0 strip246Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (41/140), (247/840), (-3/4), (-7176100041/10000000000), (2348177979/1250000000), (-15725000000000000000000/39449390041422382859607), 3⟩],
   [⟨5, (41/140), (247/840), (-1/2), (-476684041/1000000000), (2348177979/1250000000), (-10475000000000000000000/39449390041422382859607), 2⟩],
   (-4193832647375000000/4828094613825829863)⟩

theorem checked1 : input1.check 17 strip246Cell1 strip246Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (41/140), (247/840), (-1/2), (-476684041/1000000000), (2348177979/1250000000), (-10475000000000000000000/39449390041422382859607), 2⟩],
   [⟨5, (41/140), (247/840), 0, (8407329/312500000), (2348177979/1250000000), (125000000000000000000/197246950250452362779379), 2⟩],
   (-3606358828634692950971753/5471840562335940511400000)⟩

theorem checked2 : input2.check 17 strip246Cell2 strip246Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip246Box0.domain 17)
  | 0 => some ⟨strip246Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip246Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip246Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip246Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip246
