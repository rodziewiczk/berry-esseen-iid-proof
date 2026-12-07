module

public import Seventeen.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip258

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (43/140), (37/120), 0, (15827497/2000000000), (19040709313/10000000000), (-3625000000000000000000/28561063967246798709117), 2⟩],
   [⟨5, (43/140), (37/120), (1/2), (5125397823/10000000000), (19040709313/10000000000), (25000000000000000000/184264928860892801439), 2⟩],
   (10891335000000/19241204216887)⟩

theorem checked10 : input10.check 17 strip258Cell10 strip258Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (43/140), (37/120), (-1/2), (-1054757009/2500000000), (19040709313/10000000000), (25000000000000000000/184264928860892801439), 2⟩],
   [⟨6, (43/140), (37/120), 0, (126913327/1000000000), (19040709313/10000000000), (325000000000000000000/816030399241096692087), 3⟩],
   (13895049621299203791/12025752635554375000)⟩

theorem checked11 : input11.check 17 strip258Cell11 strip258Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip258Box2.domain 17)
  | 10 => some ⟨strip258Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip258Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip258Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip258
