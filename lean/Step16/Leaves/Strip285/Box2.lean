module

public import Step16.CountPlacement.Strip285

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip285

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (19/56), (143/420), (-1/2), (-1163050201/2500000000), (18954773719/10000000000), (1100000000000000000000/39805024812009951256203), 2⟩],
   [⟨6, (19/56), (143/420), 0, (27829509/400000000), (18954773719/10000000000), (11600000000000000000000/39805024812009951256203), 3⟩],
   (8393099765585340477/8321181006520000000)⟩

theorem checked25 : input25.check 16 strip285Cell25 strip285Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip285Box2.domain 16)
  | 25 => some ⟨strip285Cell25, input25.certify checked25⟩
  | _ => none

theorem covers2 : strip285Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip285
