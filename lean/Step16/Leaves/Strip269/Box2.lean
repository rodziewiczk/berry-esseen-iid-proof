module

public import Step16.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip269

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(7/8),
   [(-3/8), (9235/8192)],
   [⟨5, (269/840), (9/28), 0, (67426809/10000000000), (18680995473/10000000000), (-625000000/8172935519), 2⟩],
   [⟨5, (269/840), (9/28), (1/2), (5112907979/10000000000), (18680995473/10000000000), (25000000000000000000000/130766968332032691742083), 2⟩],
   (4412387000000/5972030956137)⟩

theorem checked11 : input11.check 16 strip269Cell11 strip269Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (269/840), (9/28), (-1/2), (-4080154533/10000000000), (18680995473/10000000000), (25000000000000000000000/130766968332032691742083), 2⟩],
   [⟨6, (269/840), (9/28), 0, (73247943/500000000), (18680995473/10000000000), (20000000000000000000000/43588989444010897247361), 3⟩],
   (11349180641463365519/9953384926895000000)⟩

theorem checked12 : input12.check 16 strip269Cell12 strip269Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip269Box2.domain 16)
  | 11 => some ⟨strip269Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip269Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip269Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip269
