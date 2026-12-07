module

public import Step16.CountPlacement.Strip303

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip303

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (101/280), (38/105), (-1/2), (-4986712669/10000000000), (961102919/500000000), (-7625000000/50457903237), 2⟩],
   [⟨6, (101/280), (38/105), 0, (157185039/10000000000), (961102919/500000000), (8800000000000000000000/80732645196020183161299), 2⟩],
   (353920000000/859571884851)⟩

theorem checked11 : input11.check 16 strip303Cell11 strip303Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (101/280), (38/105), 0, (157185039/10000000000), (961102919/500000000), (8800000000000000000000/80732645196020183161299), 2⟩],
   [⟨6, (101/280), (38/105), (1/2), (644075831/1250000000), (961102919/500000000), (29800000000000000000000/80732645196020183161299), 3⟩],
   (63947748745456401/71630990404250000)⟩

theorem checked12 : input12.check 16 strip303Cell12 strip303Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip303Box1.domain 16)
  | 11 => some ⟨strip303Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip303Cell12, input12.certify checked12⟩
  | _ => none

theorem covers1 : strip303Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip303
