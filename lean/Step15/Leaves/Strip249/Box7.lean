module

public import Step15.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip249

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input71 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (83/280), (25/84), (-1/2), (-546883877/1250000000), (17707708073/10000000000), (15625000000000000000/774712228292915915079), 2⟩],
   [⟨5, (83/280), (25/84), 0, (523485251/5000000000), (17707708073/10000000000), (78125000000000000000/258237409430971971693), 3⟩],
   (1545931250000/1333430606751)⟩

theorem checked71 : input71.check 15 strip249Cell71 strip249Box7.domain := by decide +kernel

def input72 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (83/280), (25/84), 0, (523485251/5000000000), (17707708073/10000000000), (78125000000000000000/258237409430971971693), 3⟩],
   [⟨5, (83/280), (25/84), (1/2), (6015429437/10000000000), (17707708073/10000000000), (15625000000000000000/26714214768721238451), 4⟩],
   (19204621069607344553/13334306067510000000)⟩

theorem checked72 : input72.check 15 strip249Cell72 strip249Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip249Box7.domain 15)
  | 71 => some ⟨strip249Cell71, input71.certify checked71⟩
  | 72 => some ⟨strip249Cell72, input72.certify checked72⟩
  | _ => none

theorem covers7 : strip249Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip249
