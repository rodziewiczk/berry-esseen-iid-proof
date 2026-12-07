module

public import Step16.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip307

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (307/840), (11/30), 0, (4758299/625000000), (9637888197/5000000000), (4000000000000000000000/57827329188014456832297), 2⟩],
   [⟨6, (307/840), (11/30), (1/2), (1016761467/2000000000), (9637888197/5000000000), (19000000000000000000000/57827329188014456832297), 3⟩],
   (17113133997455980491/19699676722662950000)⟩

theorem checked4 : input4.check 16 strip307Cell4 strip307Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip307Box1.domain 16)
  | 4 => some ⟨strip307Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip307Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip307
