module

public import Seventeen.CountPlacement.Strip382

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip382

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (191/420), (51/112), 0, 0, (20533190839/10000000000), (-25937500000000000000000/71866167934653294751703), 2⟩, ⟨7, (51/112), (383/840), 0, 0, (20535376119/10000000000), (-78875000000000000000000/215621449233107315411937), 2⟩],
   [⟨7, (191/420), (383/840), (1/2), (2572329667/5000000000), (20535376119/10000000000), (-26375000000000000000000/215621449233107315411937), 2⟩],
   (-2315492716837443358970897631376602655689/6392058980142338935153437500000000000000)⟩

theorem checked0 : input0.check 17 strip382Cell0 strip382Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (191/420), (383/840), (-1/2), (-2532718351/5000000000), (20535376119/10000000000), (-26375000000000000000000/215621449233107315411937), 2⟩],
   [⟨8, (191/420), (383/840), 0, (50992137/10000000000), (20535376119/10000000000), (26125000000000000000000/215621449276452220363887), 2⟩],
   (47335417500000/108899024219233)⟩

theorem checked1 : input1.check 17 strip382Cell1 strip382Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (191/420), (383/840), 0, (50992137/10000000000), (20535376119/10000000000), (26125000000000000000000/215621449276452220363887), 2⟩],
   [⟨8, (191/420), (383/840), (1/2), (2506650147/5000000000), (20535376119/10000000000), (78625000000000000000000/215621449276452220363887), 3⟩],
   (58430310885946299447/108899024219233000000)⟩

theorem checked2 : input2.check 17 strip382Cell2 strip382Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip382Box0.domain 17)
  | 0 => some ⟨strip382Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip382Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip382Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip382Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip382
