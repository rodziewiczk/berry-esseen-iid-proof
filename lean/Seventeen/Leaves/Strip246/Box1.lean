module

public import Seventeen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip246

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (41/140), (247/840), (-1/2), (-476684041/1000000000), (2348177979/1250000000), (-10475000000000000000000/39449390041422382859607), 2⟩],
   [⟨5, (41/140), (247/840), 0, (8407329/312500000), (2348177979/1250000000), (125000000000000000000/197246950250452362779379), 2⟩],
   (27926500000/615714365673)⟩

theorem checked3 : input3.check 17 strip246Cell3 strip246Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (41/140), (247/840), 0, (8407329/312500000), (2348177979/1250000000), (125000000000000000000/197246950250452362779379), 2⟩],
   [⟨5, (41/140), (247/840), (1/4), (2808759777/10000000000), (2348177979/1250000000), (26375000000000000000000/197246950250452362779379), 2⟩],
   (2142366661534360499/6157143656730000000)⟩

theorem checked4 : input4.check 17 strip246Cell4 strip246Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip246Box1.domain 17)
  | 3 => some ⟨strip246Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip246Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip246Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip246
