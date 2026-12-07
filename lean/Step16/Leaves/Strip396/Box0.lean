module

public import Step16.CountPlacement.Strip396

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip396

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (33/70), (793/1680), 0, 0, (1996866877/1000000000), (-3625000000/13104438879), 2⟩, ⟨7, (793/1680), (397/840), 0, 0, (9984994411/5000000000), (-5900000000/20968488261), 2⟩],
   [⟨7, (33/70), (397/840), (1/2), (79563093/156250000), (9984994411/5000000000), (-650000000/20968488261), 2⟩],
   (-4837675310454791222340231935960108019/71866280048389041710000000000000000000)⟩

theorem checked0 : input0.check 16 strip396Cell0 strip396Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨8, (33/70), (397/840), (-1/2), (-4925106957/10000000000), (9984994411/5000000000), (-650000000/20968488261), 2⟩],
   [⟨8, (33/70), (397/840), 0, (258964871/10000000000), (9984994411/5000000000), (46000000000000000000000/209684882652052421220663), 3⟩],
   (265361831274232007/554093136549000000)⟩

theorem checked1 : input1.check 16 strip396Cell1 strip396Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip396Box0.domain 16)
  | 0 => some ⟨strip396Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip396Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip396Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip396
