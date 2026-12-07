module

public import Step16.CountPlacement.Strip298

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip298

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (149/420), (299/840), (-1/2), (-4921344643/10000000000), (598501101/312500000), (-10250000000/100548184947), 2⟩],
   [⟨6, (149/420), (299/840), 0, (69273413/2500000000), (598501101/312500000), (8000000000000000000000/50274092484012568523121), 2⟩],
   (6702360000000/11364102103913)⟩

theorem checked8 : input8.check 16 strip298Cell8 strip298Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (149/420), (299/840), 0, (69273413/2500000000), (598501101/312500000), (8000000000000000000000/50274092484012568523121), 2⟩],
   [⟨6, (149/420), (299/840), (1/2), (5257463767/10000000000), (598501101/312500000), (21125000000000000000000/50274092484012568523121), 3⟩],
   (6854005701688458537/7430374452558500000)⟩

theorem checked9 : input9.check 16 strip298Cell9 strip298Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip298Box2.domain 16)
  | 8 => some ⟨strip298Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip298Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip298Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip298
