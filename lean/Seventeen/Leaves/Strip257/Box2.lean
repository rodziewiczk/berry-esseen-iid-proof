module

public import Seventeen.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip257

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (257/840), (43/140), 0, (89773607/10000000000), (9510131547/5000000000), (-15500000000000000000000/133141841633192598618643), 2⟩],
   [⟨5, (257/840), (43/140), (1/2), (2567467521/5000000000), (9510131547/5000000000), (4875000000000000000000/33285460415521657409437), 2⟩],
   (140191030000000/230145229021213)⟩

theorem checked10 : input10.check 17 strip257Cell10 strip257Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (257/840), (43/140), (-1/2), (-1043936221/2500000000), (9510131547/5000000000), (4875000000000000000000/33285460415521657409437), 2⟩],
   [⟨6, (257/840), (43/140), 0, (1325901431/10000000000), (9510131547/5000000000), (13625000000000000000000/33285460415521657409437), 3⟩],
   (334706034667994733429/287681536276516250000)⟩

theorem checked11 : input11.check 17 strip257Cell11 strip257Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip257Box2.domain 17)
  | 10 => some ⟨strip257Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip257Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip257Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip257
