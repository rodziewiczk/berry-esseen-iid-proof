module

public import Seventeen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip228

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (19/70), (229/840), (-1/2), (-556889481/1250000000), (4590114611/2500000000), (-1765625000000000000000/24098101704124942289103), 2⟩],
   [⟨5, (19/70), (229/840), 0, (421689899/5000000000), (4590114611/2500000000), (7675000000000000000000/38556962735267780913417), 2⟩],
   (314173125000/359092537123)⟩

theorem checked12 : input12.check 17 strip228Cell12 strip228Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (19/70), (229/840), 0, (421689899/5000000000), (4590114611/2500000000), (7675000000000000000000/38556962735267780913417), 2⟩],
   [⟨5, (19/70), (229/840), (1/2), (2927228803/5000000000), (4590114611/2500000000), (18175000000000000000000/38556962735267780913417), 4⟩],
   (21682994013869404223/14363701484920000000)⟩

theorem checked13 : input13.check 17 strip228Cell13 strip228Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip228Box2.domain 17)
  | 12 => some ⟨strip228Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip228Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip228Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip228
