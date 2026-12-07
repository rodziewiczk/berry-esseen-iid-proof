module

public import Step16.CountPlacement.Strip283

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip283

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input28 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (283/840), (71/210), (-1/2), (-2298292453/5000000000), (378448917/200000000), (19000000000000000000000/397371362892099342840723), 2⟩],
   [⟨6, (283/840), (71/210), 0, (387638123/5000000000), (378448917/200000000), (124000000000000000000000/397371362892099342840723), 3⟩],
   (19852409941097070729/19402242823028359375)⟩

theorem checked28 : input28.check 16 strip283Cell28 strip283Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip283Box2.domain 16)
  | 28 => some ⟨strip283Cell28, input28.certify checked28⟩
  | _ => none

theorem covers2 : strip283Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip283
