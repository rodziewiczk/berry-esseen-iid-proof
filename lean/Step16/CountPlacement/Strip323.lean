module

public import Step16.Cover.Strip323

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip323Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 0 (by decide +kernel)⟩

def strip323Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 1 (by decide +kernel)⟩

def strip323Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 2 (by decide +kernel)⟩

def strip323Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 3 (by decide +kernel)⟩

def strip323Box0 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(-70287/50000), (106789/100000)⟩, (322/3125), (23261/25000), (36617/100000), (52327/100000), (322/3125), (9629/100000), (47287550759/43750000000), ⟨(4864825273/10000000000), (2466671723/5000000000)⟩, ⟨(-173374955394501/250000000000000), (263413406627447/500000000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell0, strip323Cell1, strip323Cell2, strip323Cell3]⟩]⟩

theorem strip323Box0_checked : strip323Box0.check 16 = true := by decide +kernel

def strip323Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip323Box0, strip323Box0_checked⟩]

end Sharp.Step16.CountPlacement
