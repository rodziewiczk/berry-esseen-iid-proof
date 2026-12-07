module

public import Seventeen.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip275

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (55/168), (23/70), (-1/2), (-2379986349/5000000000), (1210373161/625000000), (-6000000000000000000000/135561794000651943633863), 2⟩],
   [⟨6, (55/168), (23/70), 0, (253883301/5000000000), (1210373161/625000000), (7250000000000000000000/33890448507386640394407), 3⟩],
   (611590350000/729108945037)⟩

theorem checked10 : input10.check 17 strip275Cell10 strip275Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (55/168), (23/70), 0, (253883301/5000000000), (1210373161/625000000), (7250000000000000000000/33890448507386640394407), 3⟩],
   [⟨6, (55/168), (23/70), (1/2), (1370914063/2500000000), (1210373161/625000000), (16000000000000000000000/33890448507386640394407), 4⟩],
   (1076449821849684163791/911386181296250000000)⟩

theorem checked11 : input11.check 17 strip275Cell11 strip275Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip275Box2.domain 17)
  | 10 => some ⟨strip275Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip275Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip275Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip275
