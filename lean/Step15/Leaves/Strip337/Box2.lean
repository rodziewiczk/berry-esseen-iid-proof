module

public import Step15.CountPlacement.Strip337

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip337

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (337/840), (45/112), 0, 0, (1898765207/1000000000), (-1875000000000000000000/132913564479700211125667), 2⟩, ⟨6, (45/112), (169/420), 0, 0, (4748063963/2500000000), (-1250000000000000000000/66472895471413857070463), 2⟩],
   [⟨6, (337/840), (169/420), (1/2), (4957644959/10000000000), (4748063963/2500000000), (1625000000000000000/6647289548498646201), 3⟩],
   (756133505081681698251/1038550348564656250000)⟩

theorem checked4 : input4.check 15 strip337Cell4 strip337Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip337Box2.domain 15)
  | 4 => some ⟨strip337Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip337Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip337
