module

public import Seventeen.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip269

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (269/840), (9/28), (-1/2), (-4747443229/10000000000), (9627964691/5000000000), (-16875000000000000000000/33697876416193895590223), 3⟩],
   [⟨5, (269/840), (9/28), 0, (9866241/5000000000), (9627964691/5000000000), (-8125000000000000000000/33697876416193895590223), 2⟩],
   (-13125879040326016672542562709740621302629/17160395790359438692245000000000000000000)⟩

theorem checked0 : input0.check 17 strip269Cell0 strip269Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (269/840), (9/28), 0, (9866241/5000000000), (9627964691/5000000000), (-8125000000000000000000/33697876416193895590223), 2⟩],
   [⟨5, (269/840), (9/28), (1/4), (2531916699/10000000000), (9627964691/5000000000), (-3750000000000000000000/33697876416193895590223), 2⟩],
   (-604278591728242492298643/953355321686635482902500)⟩

theorem checked1 : input1.check 17 strip269Cell1 strip269Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip269Box0.domain 17)
  | 0 => some ⟨strip269Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip269Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip269Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip269
