module

public import Step16.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip311

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (311/840), (13/35), 0, (7637971/10000000000), (19327468029/10000000000), (31250000000000000000/1056970908000264242727), 2⟩],
   [⟨6, (311/840), (13/35), (1/2), (5027823833/10000000000), (19327468029/10000000000), (101562500000000000000/352323636000088080909), 3⟩],
   (362373358264254477/393272370610600000)⟩

theorem checked4 : input4.check 16 strip311Cell4 strip311Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip311Box1.domain 16)
  | 4 => some ⟨strip311Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip311Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip311
