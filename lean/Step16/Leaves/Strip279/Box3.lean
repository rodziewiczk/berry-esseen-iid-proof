module

public import Step16.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip279

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input39 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (93/280), (66597906938123/200000000000000), 0, (8984487/2500000000), (9425656571/5000000000), (-4097906938123/23564141425000), 2⟩],
   [⟨5, (93/280), (66597906938123/200000000000000), (1/2), (2549844863/5000000000), (9425656571/5000000000), (286945741583600000000/3141885524000785471381), 2⟩],
   (1815222500000/5119279228437)⟩

theorem checked39 : input39.check 16 strip279Cell39 strip279Box3.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (93/280), (1/3), (-1/2), (-223631173/500000000), (589255651/312500000), (625000000000000000000/7071067812001767766953), 2⟩],
   [⟨6, (93/280), (1/3), 0, (947753739/10000000000), (589255651/312500000), (2500000000000000000000/7071067812001767766953), 3⟩],
   (6747469194052993/6399099035546250)⟩

theorem checked40 : input40.check 16 strip279Cell40 strip279Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip279Box3.domain 16)
  | 39 => some ⟨strip279Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip279Cell40, input40.certify checked40⟩
  | _ => none

theorem covers3 : strip279Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip279
