module

public import Step15.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip307

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (307/840), (11/30), (-1/2), (-477613381/1000000000), (18663690239/10000000000), 0, 2⟩],
   [⟨6, (307/840), (11/30), 0, (532815599/10000000000), (18663690239/10000000000), (156250000000000000000/583240320054197363331), 3⟩],
   (5519139812411980986/6156148975832171875)⟩

theorem checked8 : input8.check 15 strip307Cell8 strip307Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(3/4),
   [0],
   [⟨6, (8590750328113/23437500000000), (11/30), 0, (170856891/2500000000), (18663690239/10000000000), (156250000000000000000/583240320054197363331), 3⟩],
   [⟨6, (8590750328113/23437500000000), (11/30), (1/2), (350951509/625000000), (18663690239/10000000000), (312500000000000000000/583240320054197363331), 4⟩],
   (137494514618841203613281250000000000/153646421117840609013854030541251719)⟩

theorem checked9 : input9.check 15 strip307Cell9 strip307Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip307Box2.domain 15)
  | 8 => some ⟨strip307Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip307Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip307Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip307
