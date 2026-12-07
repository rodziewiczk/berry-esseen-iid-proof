module

public import Step16.CountPlacement.Strip283

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip283

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (283/840), (71/210), (-1/2), (-2417833383/5000000000), (378448917/200000000), (-23875000000/49671420351), 3⟩],
   [⟨5, (283/840), (27/80), 0, 0, (29553563/15625000), (-1000000000/4728570079), 2⟩, ⟨5, (27/80), (71/210), 0, 0, (378448917/200000000), (-10750000000/49671420351), 2⟩],
   (-12513780933481036715608959440610034148553/19395650613304431804919843750000000000000)⟩

theorem checked0 : input0.check 16 strip283Cell0 strip283Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (283/840), (27/80), 0, 0, (29553563/15625000), (-1000000000/4728570079), 2⟩, ⟨5, (27/80), (71/210), 0, 0, (378448917/200000000), (-10750000000/49671420351), 2⟩],
   [⟨5, (283/840), (71/210), (1/4), (2484388257/10000000000), (378448917/200000000), (-4187500000/49671420351), 2⟩],
   (-243282102480603649247059548/387913012266088636098396875)⟩

theorem checked1 : input1.check 16 strip283Cell1 strip283Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip283Box0.domain 16)
  | 0 => some ⟨strip283Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip283Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip283Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip283
