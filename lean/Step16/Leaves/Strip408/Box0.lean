module

public import Step16.CountPlacement.Strip408

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip408

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨7, (17/35), (3892304192023749/8000000000000000), 0, (4518163/312500000), (9996374847/5000000000), (-392304192023749/999637484600000), 3⟩],
   [⟨7, (17/35), (3892304192023749/8000000000000000), (1/2), (2687272083/5000000000), (9996374847/5000000000), (-142304192023749/999637484600000), 2⟩],
   (-1360552954995131661555040171080058309000000/3173595617352536156457835963799534892690877)⟩

theorem checked0 : input0.check 16 strip408Cell0 strip408Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨8, (17/35), (409/840), (-1/2), (-5001251651/10000000000), (19993139413/10000000000), (-15250000000/104963981913), 2⟩],
   [⟨8, (17/35), (409/840), 0, (49020847/5000000000), (19993139413/10000000000), (22000000000000000000000/209927963868052481990967), 2⟩],
   (279265000000/764687691351)⟩

theorem checked1 : input1.check 16 strip408Cell1 strip408Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨8, (17/35), (409/840), 0, (49020847/5000000000), (19993139413/10000000000), (22000000000000000000000/209927963868052481990967), 2⟩],
   [⟨8, (17/35), (409/840), (1/2), (5061020051/10000000000), (19993139413/10000000000), (74500000000000000000000/209927963868052481990967), 3⟩],
   (2059536594655986187/4894001224646400000)⟩

theorem checked2 : input2.check 16 strip408Cell2 strip408Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip408Box0.domain 16)
  | 0 => some ⟨strip408Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip408Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip408Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip408Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip408
