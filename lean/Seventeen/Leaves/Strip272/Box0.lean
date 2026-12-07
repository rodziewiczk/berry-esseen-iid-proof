module

public import Seventeen.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip272

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (34/105), (13/40), (-1/2), (-188613191/400000000), (3862317957/2000000000), (-5125000000000000000000/9655794890539487036633), 3⟩],
   [⟨5, (34/105), (13/40), 0, (21146341/10000000000), (3862317957/2000000000), (-2625000000000000000000/9655794890539487036633), 2⟩],
   (-6483852545155555419566570524127/7497379323516332031250000000000)⟩

theorem checked0 : input0.check 17 strip272Cell0 strip272Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (34/105), (13/40), 0, (21146341/10000000000), (3862317957/2000000000), (-2625000000000000000000/9655794890539487036633), 2⟩],
   [⟨5, (34/105), (13/40), (1/4), (506142553/2000000000), (3862317957/2000000000), (-125000000000000000000/877799535503589730603), 2⟩],
   (-21990628936904277699753/35096303667569024000000)⟩

theorem checked1 : input1.check 17 strip272Cell1 strip272Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip272Box0.domain 17)
  | 0 => some ⟨strip272Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip272Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip272Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip272
