module

public import Eighteen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip248

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (83/280), 0, (55180789/5000000000), (4843846691/2500000000), (-2937500000000000000000/16953463417340029251231), 2⟩],
   [⟨5, (31/105), (83/280), (1/2), (1030722177/2000000000), (4843846691/2500000000), (143750000000000000000/1695346342105633582211), 2⟩],
   (39271640625/100616100553)⟩

theorem checked10 : input10.check 18 strip248Cell10 strip248Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (31/105), (83/280), (-1/2), (-864415269/2000000000), (4843846691/2500000000), (143750000000000000000/1695346342105633582211), 2⟩],
   [⟨6, (31/105), (83/280), 0, (555183427/5000000000), (4843846691/2500000000), (581250000000000000000/1695346342105633582211), 3⟩],
   (125544551128916133627/104640744575120000000)⟩

theorem checked11 : input11.check 18 strip248Cell11 strip248Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip248Box2.domain 18)
  | 10 => some ⟨strip248Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip248Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip248Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip248
