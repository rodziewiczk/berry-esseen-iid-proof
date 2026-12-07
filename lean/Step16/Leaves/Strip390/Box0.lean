module

public import Step16.CountPlacement.Strip390

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip390

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨7, (13/28), (223/480), 0, 0, (623430103/312500000), (-3250000000/14962322469), 2⟩, ⟨7, (223/480), (781/1680), 0, 0, (1246912819/625000000), (-920000000/4189627071), 2⟩, ⟨7, (781/1680), (521/1120), 0, 0, (19951439773/10000000000), (-7750000000/34915019601), 2⟩, ⟨7, (521/1120), (391/840), 0, 0, (19952267303/10000000000), (-940000000/4189976133), 2⟩],
   [⟨7, (13/28), (391/840), (1/2), (5016878051/10000000000), (19952267303/10000000000), (5500000000000000000000/209498806692052374701673), 2⟩],
   (22341200000/194501914893)⟩

theorem checked0 : input0.check 16 strip390Cell0 strip390Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨8, (13/28), (391/840), (-1/2), (-97089681/200000000), (19952267303/10000000000), (5500000000000000000000/209498806692052374701673), 2⟩],
   [⟨8, (13/28), (391/840), 0, (11689317/312500000), (19952267303/10000000000), (58000000000000000000000/209498806692052374701673), 3⟩],
   (2742431269986990239/5402830969250000000)⟩

theorem checked1 : input1.check 16 strip390Cell1 strip390Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip390Box0.domain 16)
  | 0 => some ⟨strip390Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip390Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip390Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip390
