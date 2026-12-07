module

public import Step15.CountPlacement.Strip327

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip327

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (109/280), (41/105), 0, (26087839/5000000000), (9447311823/5000000000), (9765625000000000000/129162466341014532237), 2⟩],
   [⟨6, (109/280), (41/105), (1/2), (631645497/1250000000), (9447311823/5000000000), (4882812500000000000/14351385149001614693), 3⟩],
   (2458933093515837393/3155610506410937500)⟩

theorem checked4 : input4.check 15 strip327Cell4 strip327Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip327Box2.domain 15)
  | 4 => some ⟨strip327Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip327Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip327
