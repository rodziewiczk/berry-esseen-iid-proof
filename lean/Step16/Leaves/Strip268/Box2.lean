module

public import Step16.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip268

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(7/8),
   [(-3/8), (9235/8192)],
   [⟨5, (67/210), (269/840), 0, (3234321/400000000), (9331359121/5000000000), (-162500000/2449481769), 2⟩],
   [⟨5, (67/210), (269/840), (1/2), (5124876337/10000000000), (9331359121/5000000000), (79000000000000000000000/391917083124097979270781), 2⟩],
   (11589497500000/14885921030409)⟩

theorem checked13 : input13.check 16 strip268Cell13 strip268Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (67/210), (269/840), (-1/2), (-806745211/2000000000), (9331359121/5000000000), (79000000000000000000000/391917083124097979270781), 3⟩],
   [⟨6, (67/210), (269/840), 0, (190511287/1250000000), (9331359121/5000000000), (184000000000000000000000/391917083124097979270781), 3⟩],
   (731499532718890201/636150471385000000)⟩

theorem checked14 : input14.check 16 strip268Cell14 strip268Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip268Box2.domain 16)
  | 13 => some ⟨strip268Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip268Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip268Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip268
