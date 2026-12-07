module

public import Seventeen.CountPlacement.Strip370

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip370

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (37/84), (1481/3360), 0, 0, (1279399333/625000000), (-10356250000000000000000/42987817585298879011719), 2⟩, ⟨7, (1481/3360), (247/560), 0, 0, (409436989/200000000), (-34875000000000000000000/143302946120957734322519), 2⟩, ⟨7, (247/560), (1483/3360), 0, 0, (10236651057/5000000000), (-1390625000000000000000/5657096635877410820943), 2⟩, ⟨7, (1483/3360), (53/120), 0, 0, (511868683/250000000), (-7625000000000000000000/30712120975559545017969), 2⟩],
   [⟨7, (37/84), (53/120), (1/2), (1242574759/2500000000), (511868683/250000000), (-125000000000000000000/30712120975559545017969), 2⟩],
   (55853000000/2877721968577)⟩

theorem checked0 : input0.check 17 strip370Cell0 strip370Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨8, (37/84), (53/120), (-1/2), (-61863769/125000000), (511868683/250000000), (-125000000000000000000/30712120975559545017969), 2⟩],
   [⟨8, (37/84), (53/120), 0, (262708389/10000000000), (511868683/250000000), (7375000000000000000000/30712120981751652239853), 3⟩],
   (213274650129439576041/359715246072125000000)⟩

theorem checked1 : input1.check 17 strip370Cell1 strip370Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip370Box0.domain 17)
  | 0 => some ⟨strip370Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip370Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip370Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip370
