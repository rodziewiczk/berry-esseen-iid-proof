module

public import Eighteen.CountPlacement.Strip366

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip366

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (61/140), (733/1680), 0, 0, (10520198927/5000000000), (-59750000000000000000000/147282784953971133751389), 2⟩, ⟨7, (733/1680), (367/840), 0, 0, (10521812863/5000000000), (-1210000000000000000000/2946107601321773929299), 2⟩],
   [⟨7, (61/140), (367/840), (1/2), (2584523371/5000000000), (10521812863/5000000000), (-170000000000000000000/982035867107257976433), 2⟩],
   (-968901695261824019480406448997042439/1796549943756456904375000000000000000)⟩

theorem checked0 : input0.check 18 strip366Cell0 strip366Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (61/140), (367/840), (-1/2), (-1026277931/2000000000), (10521812863/5000000000), (-170000000000000000000/982035867107257976433), 2⟩],
   [⟨8, (61/140), (733/1680), 0, 0, (10520198927/5000000000), (64062500000000000000/920517406148152084041), 2⟩, ⟨8, (733/1680), (367/840), 0, 0, (10521812863/5000000000), (118750000000000000000/1841317251197773768573), 2⟩],
   (5555000000/21604898321)⟩

theorem checked1 : input1.check 18 strip366Cell1 strip366Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (61/140), (733/1680), 0, 0, (10520198927/5000000000), (64062500000000000000/920517406148152084041), 2⟩, ⟨8, (733/1680), (367/840), 0, 0, (10521812863/5000000000), (118750000000000000000/1841317251197773768573), 2⟩],
   [⟨8, (61/140), (367/840), (1/2), (2469181919/5000000000), (10521812863/5000000000), (6250000000000000000/20688957878626671557), 3⟩],
   (52000154248826721/86419593284000000)⟩

theorem checked2 : input2.check 18 strip366Cell2 strip366Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip366Box0.domain 18)
  | 0 => some ⟨strip366Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip366Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip366Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip366Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip366
