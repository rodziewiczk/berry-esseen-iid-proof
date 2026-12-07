module

public import Step16.CountPlacement.Strip284

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip284

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input37 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (71/210), (19/56), (-1/2), (-4624906717/10000000000), (4734669137/2500000000), (5000000000000000000000/132570735836033142683959), 2⟩],
   [⟨6, (71/210), (19/56), 0, (734964303/10000000000), (4734669137/2500000000), (40000000000000000000000/132570735836033142683959), 3⟩],
   (37940868321168990681/37349123614782400000)⟩

theorem checked37 : input37.check 16 strip284Cell37 strip284Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip284Box2.domain 16)
  | 37 => some ⟨strip284Cell37, input37.certify checked37⟩
  | _ => none

theorem covers2 : strip284Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip284
