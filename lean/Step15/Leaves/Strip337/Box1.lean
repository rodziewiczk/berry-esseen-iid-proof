module

public import Step15.CountPlacement.Strip337

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip337

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (337/840), (169/420), (-1/2), (-5092863301/10000000000), (4748063963/2500000000), (-18750000000000000000000/66472895471413857070463), 2⟩],
   [⟨6, (337/840), (45/112), 0, 0, (1898765207/1000000000), (-1875000000000000000000/132913564479700211125667), 2⟩, ⟨6, (45/112), (169/420), 0, 0, (4748063963/2500000000), (-1250000000000000000000/66472895471413857070463), 2⟩],
   (-9063055062857206320938208931891798833/316732160670100198936250000000000000000)⟩

theorem checked2 : input2.check 15 strip337Cell2 strip337Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (337/840), (45/112), 0, 0, (1898765207/1000000000), (-1875000000000000000000/132913564479700211125667), 2⟩, ⟨6, (45/112), (169/420), 0, 0, (4748063963/2500000000), (-1250000000000000000000/66472895471413857070463), 2⟩],
   [⟨6, (337/840), (169/420), (1/2), (4957644959/10000000000), (4748063963/2500000000), (1625000000000000000/6647289548498646201), 3⟩],
   (356904869669676196029/1038550348564656250000)⟩

theorem checked3 : input3.check 15 strip337Cell3 strip337Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip337Box1.domain 15)
  | 2 => some ⟨strip337Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip337Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip337Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip337
