module

public import Step16.CountPlacement.Strip367

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip367

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (367/840), (46/105), (-1/2), (-1023296249/2000000000), (19846120043/10000000000), (-2675000000/10419213021), 2⟩],
   [⟨7, (367/840), (7/16), 0, 0, (19843134833/10000000000), 0, 2⟩, ⟨7, (7/16), (46/105), 0, 0, (19846120043/10000000000), (-50000000/10419213021), 2⟩],
   (268094400000/17220331875373)⟩

theorem checked0 : input0.check 16 strip367Cell0 strip367Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (367/840), (7/16), 0, 0, (19843134833/10000000000), 0, 2⟩, ⟨7, (7/16), (46/105), 0, 0, (19846120043/10000000000), (-50000000/10419213021), 2⟩],
   [⟨7, (367/840), (46/105), (1/2), (1234050573/2500000000), (19846120043/10000000000), (103000000000000000000000/416768520924104192130231), 3⟩],
   (667272392249740797933/1076270742210812500000)⟩

theorem checked1 : input1.check 16 strip367Cell1 strip367Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip367Box0.domain 16)
  | 0 => some ⟨strip367Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip367Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip367Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip367
