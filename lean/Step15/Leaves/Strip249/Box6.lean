module

public import Step15.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip249

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input68 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (83/280), (25/84), (-1/2), (-546883877/1250000000), (17707708073/10000000000), (15625000000000000000/774712228292915915079), 2⟩],
   [⟨5, (83/280), (25/84), (-1/4), (-407894539/2500000000), (17707708073/10000000000), (125000000000000000000/774712228292915915079), 2⟩],
   (847768750000/1333430606751)⟩

theorem checked68 : input68.check 15 strip249Cell68 strip249Box6.domain := by decide +kernel

def input69 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (83/280), (25/84), (-1/4), (-407894539/2500000000), (17707708073/10000000000), (125000000000000000000/774712228292915915079), 2⟩],
   [⟨5, (83/280), (25/84), 0, (523485251/5000000000), (17707708073/10000000000), (78125000000000000000/258237409430971971693), 3⟩],
   (1545931250000/1333430606751)⟩

theorem checked69 : input69.check 15 strip249Cell69 strip249Box6.domain := by decide +kernel

def input70 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (83/280), (25/84), 0, (523485251/5000000000), (17707708073/10000000000), (78125000000000000000/258237409430971971693), 3⟩],
   [⟨5, (83/280), (25/84), (1/2), (6015429437/10000000000), (17707708073/10000000000), (15625000000000000000/26714214768721238451), 4⟩],
   (13835810412790099769/8889537378340000000)⟩

theorem checked70 : input70.check 15 strip249Cell70 strip249Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip249Box6.domain 15)
  | 68 => some ⟨strip249Cell68, input68.certify checked68⟩
  | 69 => some ⟨strip249Cell69, input69.certify checked69⟩
  | 70 => some ⟨strip249Cell70, input70.certify checked70⟩
  | _ => none

theorem covers6 : strip249Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip249
