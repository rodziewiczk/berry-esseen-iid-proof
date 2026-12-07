module

public import Seventeen.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip258

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (43/140), (37/120), (1/4), (840589363/2500000000), (19040709313/10000000000), (-14875000000000000000000/28561063967246798709117), 3⟩],
   [⟨4, (43/140), (37/120), (1/2), (2995178903/5000000000), (19040709313/10000000000), (-125000000000000000000/320910831092660659653), 3⟩],
   (-642814159507970041475862265616781633/505973938825464396464843750000000000)⟩

theorem checked0 : input0.check 17 strip258Cell0 strip258Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (43/140), (37/120), (-1/2), (-4808859451/10000000000), (19040709313/10000000000), (-125000000000000000000/320910831092660659653), 3⟩],
   [⟨5, (43/140), (37/120), 0, (15827497/2000000000), (19040709313/10000000000), (-3625000000000000000000/28561063967246798709117), 2⟩],
   (-18247960929210990840483/29606703620415745256000)⟩

theorem checked1 : input1.check 17 strip258Cell1 strip258Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip258Box0.domain 17)
  | 0 => some ⟨strip258Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip258Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip258Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip258
