module

public import Step16.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip268

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨4, (67/210), (269/840), (1/4), (783593491/2500000000), (9331359121/5000000000), (-1146875000/2449481769), 3⟩],
   [⟨4, (67/210), (269/840), (1/2), (5763130793/10000000000), (9331359121/5000000000), (-818750000/2449481769), 2⟩],
   (-9126422843963040424415024046718883199/8947997647281054756367187500000000000)⟩

theorem checked0 : input0.check 16 strip268Cell0 strip268Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (67/210), (269/840), (-1/2), (-4877878379/10000000000), (9331359121/5000000000), (-818750000/2449481769), 2⟩],
   [⟨5, (67/210), (269/840), 0, (3234321/400000000), (9331359121/5000000000), (-162500000/2449481769), 2⟩],
   (-318588006349723095953667/512601375709974829120000)⟩

theorem checked1 : input1.check 16 strip268Cell1 strip268Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip268Box0.domain 16)
  | 0 => some ⟨strip268Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip268Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip268Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip268
