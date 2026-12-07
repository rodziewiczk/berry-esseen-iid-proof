module

public import Seventeen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip243

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (81/280), (61/210), 0, (338888563/10000000000), (18718162691/10000000000), (812500000000000000000/24567588533057265354729), 2⟩],
   [⟨5, (81/280), (61/210), (1/2), (5369571111/10000000000), (18718162691/10000000000), (7375000000000000000000/24567588533057265354729), 3⟩],
   (91040390000000/73088510539167)⟩

theorem checked7 : input7.check 17 strip243Cell7 strip243Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (81/280), (61/210), (-1/2), (-3401297221/10000000000), (18718162691/10000000000), (7375000000000000000000/24567588533057265354729), 3⟩],
   [⟨6, (81/280), (61/210), 0, (3668823/16000000), (18718162691/10000000000), (13937500000000000000000/24567588533057265354729), 4⟩],
   (1475110353327841657/1127909113258750000)⟩

theorem checked8 : input8.check 17 strip243Cell8 strip243Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip243Box2.domain 17)
  | 7 => some ⟨strip243Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip243Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip243Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip243
