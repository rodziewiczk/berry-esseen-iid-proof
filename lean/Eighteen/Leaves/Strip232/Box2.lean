module

public import Eighteen.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip232

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input36 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (29/105), (233/840), 0, (178021877/5000000000), (18994561521/10000000000), (3125000000000000000/831012066595604836789), 2⟩],
   [⟨5, (29/105), (233/840), (1/2), (5390548441/10000000000), (18994561521/10000000000), (221875000000000000000/831012066595604836789), 3⟩],
   (11624405625/9854352337)⟩

theorem checked36 : input36.check 18 strip232Cell36 strip232Box2.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (29/105), (233/840), (-1/2), (-1739587241/5000000000), (18994561521/10000000000), (221875000000000000000/831012066595604836789), 3⟩],
   [⟨6, (29/105), (233/840), 0, (2186645641/10000000000), (18994561521/10000000000), (440625000000000000000/831012066595604836789), 4⟩],
   (520182651518455094631/394174093480000000000)⟩

theorem checked37 : input37.check 18 strip232Cell37 strip232Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip232Box2.domain 18)
  | 36 => some ⟨strip232Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip232Cell37, input37.certify checked37⟩
  | _ => none

theorem covers2 : strip232Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip232
