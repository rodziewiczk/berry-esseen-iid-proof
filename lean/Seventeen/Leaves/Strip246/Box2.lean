module

public import Seventeen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip246

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (41/140), (247/840), 0, (8407329/312500000), (2348177979/1250000000), (125000000000000000000/197246950250452362779379), 2⟩],
   [⟨5, (41/140), (247/840), (1/2), (1325938881/2500000000), (2348177979/1250000000), (52625000000000000000000/197246950250452362779379), 3⟩],
   (2038634500000/1847143097019)⟩

theorem checked5 : input5.check 17 strip246Cell5 strip246Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (41/140), (247/840), (-1/2), (-3596269437/10000000000), (2348177979/1250000000), (52625000000000000000000/197246950250452362779379), 3⟩],
   [⟨6, (41/140), (247/840), 0, (257039993/1250000000), (2348177979/1250000000), (105125000000000000000000/197246950250452362779379), 4⟩],
   (13055421258081038851/10261906094550000000)⟩

theorem checked6 : input6.check 17 strip246Cell6 strip246Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip246Box2.domain 17)
  | 5 => some ⟨strip246Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip246Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip246Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip246
