module

public import Step16.CountPlacement.Strip288

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip288

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (12/35), (289/840), (-1/2), (-4728102177/10000000000), (19002267439/10000000000), (-250000000/99761904039), 2⟩],
   [⟨6, (12/35), (289/840), 0, (146098521/2500000000), (19002267439/10000000000), (400000000000000000000/1534798524000383699631), 3⟩],
   (34908125000/36390923587)⟩

theorem checked14 : input14.check 16 strip288Cell14 strip288Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (12/35), (289/840), 0, (146098521/2500000000), (19002267439/10000000000), (400000000000000000000/1534798524000383699631), 3⟩],
   [⟨6, (12/35), (289/840), (1/2), (2767497563/5000000000), (19002267439/10000000000), (10450000000000000000000/19952380812004988095203), 4⟩],
   (4316033385472316893/4366910830440000000)⟩

theorem checked15 : input15.check 16 strip288Cell15 strip288Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip288Box2.domain 16)
  | 14 => some ⟨strip288Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip288Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip288Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip288
