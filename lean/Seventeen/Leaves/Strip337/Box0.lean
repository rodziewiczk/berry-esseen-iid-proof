module

public import Seventeen.CountPlacement.Strip337

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip337

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (337/840), (169/420), 0, (292073/312500000), (10109400163/5000000000), (-88250000000000000000000/212297403399102111549459), 3⟩],
   [⟨6, (337/840), (169/420), (1/2), (1031694137/2000000000), (10109400163/5000000000), (-250000000000000000000/1484597226567147633213), 2⟩],
   (-130705324679018107554710665425135521067/258481782066305175267400000000000000000)⟩

theorem checked0 : input0.check 17 strip337Cell0 strip337Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (337/840), (169/420), (-1/2), (-1275089339/2500000000), (10109400163/5000000000), (-250000000000000000000/1484597226567147633213), 2⟩],
   [⟨7, (337/840), (45/112), 0, 0, (20213899227/10000000000), (1484375000000000000000/17687161825639948724873), 2⟩, ⟨7, (45/112), (169/420), 0, 0, (10109400163/5000000000), (26800000000000000000/339675845507913936483), 2⟩],
   (10120563600000/33233611154069)⟩

theorem checked1 : input1.check 17 strip337Cell1 strip337Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (337/840), (45/112), 0, 0, (20213899227/10000000000), (1484375000000000000000/17687161825639948724873), 2⟩, ⟨7, (45/112), (169/420), 0, 0, (10109400163/5000000000), (26800000000000000000/339675845507913936483), 2⟩],
   [⟨7, (337/840), (169/420), (1/2), (4992751823/10000000000), (10109400163/5000000000), (110800000000000000000/339675845507913936483), 3⟩],
   (394345263255416783793/519275174282328125000)⟩

theorem checked2 : input2.check 17 strip337Cell2 strip337Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip337Box0.domain 17)
  | 0 => some ⟨strip337Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip337Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip337Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip337Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip337
