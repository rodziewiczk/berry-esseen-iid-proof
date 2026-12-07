module

public import Seventeen.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip268

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input36 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (67/210), (269/840), (-1/2), (-2289275273/5000000000), (19237089643/10000000000), (5875000000000000000000/201989441275545216233829), 2⟩],
   [⟨6, (67/210), (269/840), 0, (388873003/5000000000), (19237089643/10000000000), (58375000000000000000000/201989441275545216233829), 3⟩],
   (1535957500000/1353265548219)⟩

theorem checked36 : input36.check 17 strip268Cell36 strip268Box2.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (67/210), (269/840), 0, (388873003/5000000000), (19237089643/10000000000), (58375000000000000000000/201989441275545216233829), 3⟩],
   [⟨6, (67/210), (269/840), (1/2), (1147078411/2000000000), (19237089643/10000000000), (110875000000000000000000/201989441275545216233829), 4⟩],
   (30262104406460167717/24809868384015000000)⟩

theorem checked37 : input37.check 17 strip268Cell37 strip268Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip268Box2.domain 17)
  | 36 => some ⟨strip268Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip268Cell37, input37.certify checked37⟩
  | _ => none

theorem covers2 : strip268Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip268
