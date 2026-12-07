module

public import Step16.CountPlacement.Strip285

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip285

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (19/56), (143/420), (-1/2), (-4818597773/10000000000), (18954773719/10000000000), (-49750000000/99512562009), 3⟩],
   [⟨5, (19/56), (571/1680), 0, 0, (18946741803/10000000000), (-460000000/1989407889), 2⟩, ⟨5, (571/1680), (143/420), 0, 0, (18954773719/10000000000), (-23500000000/99512562009), 2⟩],
   (-73908673314503168817651122146610307/104845771439894186523437500000000000)⟩

theorem checked0 : input0.check 16 strip285Cell0 strip285Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (19/56), (571/1680), 0, 0, (18946741803/10000000000), (-460000000/1989407889), 2⟩, ⟨5, (571/1680), (143/420), 0, 0, (18954773719/10000000000), (-23500000000/99512562009), 2⟩],
   [⟨5, (19/56), (143/420), (1/4), (7751697/31250000), (18954773719/10000000000), (-10375000000/99512562009), 2⟩],
   (-965963884098613992197424/1551717417310433960546875)⟩

theorem checked1 : input1.check 16 strip285Cell1 strip285Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip285Box0.domain 16)
  | 0 => some ⟨strip285Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip285Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip285Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip285
