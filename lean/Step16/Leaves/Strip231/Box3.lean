module

public import Step16.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip231

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input40 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (11/40), (29/105), (-1/2), (-2092852023/5000000000), (17884487001/10000000000), (17000000000000000000000/375574227084093893556771), 2⟩],
   [⟨5, (11/40), (29/105), (-1/4), (-88481009/625000000), (17884487001/10000000000), (69500000000000000000000/375574227084093893556771), 2⟩],
   (558530000000/712190272453)⟩

theorem checked40 : input40.check 16 strip231Cell40 strip231Box3.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (11/40), (29/105), (-1/4), (-88481009/625000000), (17884487001/10000000000), (69500000000000000000000/375574227084093893556771), 2⟩],
   [⟨5, (11/40), (29/105), 0, (1279179307/10000000000), (17884487001/10000000000), (122000000000000000000000/375574227084093893556771), 3⟩],
   (957480000000/712190272453)⟩

theorem checked41 : input41.check 16 strip231Cell41 strip231Box3.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (11/40), (29/105), 0, (1279179307/10000000000), (17884487001/10000000000), (122000000000000000000000/375574227084093893556771), 3⟩],
   [⟨5, (11/40), (29/105), (1/2), (6259139473/10000000000), (17884487001/10000000000), (227000000000000000000000/375574227084093893556771), 4⟩],
   (689025433304146057/445118920283125000)⟩

theorem checked42 : input42.check 16 strip231Cell42 strip231Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip231Box3.domain 16)
  | 40 => some ⟨strip231Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip231Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip231Cell42, input42.certify checked42⟩
  | _ => none

theorem covers3 : strip231Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip231
