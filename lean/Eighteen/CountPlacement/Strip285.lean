module

public import Eighteen.Cover.Strip285

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip285Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/56), (143/420)⟩, ⟨(1/4), (1/2)⟩, strip285From0.certified 0 (by decide +kernel)⟩

def strip285Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From0.certified 1 (by decide +kernel)⟩

def strip285Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(19/56), (143/420)⟩, ⟨0, (1/4)⟩, strip285From0.certified 2 (by decide +kernel)⟩

def strip285Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(19/56), (143/420)⟩, ⟨(1/4), (1/2)⟩, strip285From0.certified 3 (by decide +kernel)⟩

def strip285Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From0.certified 4 (by decide +kernel)⟩

def strip285Box0 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(-78827/50000), (117799/100000)⟩, (13161/100000), (92621/100000), (37773/100000), (58917/100000), (13161/100000), (329/3125), (2441350067369/2100000000000), ⟨(295916821/625000000), (601902999/1250000000)⟩, ⟨(-47446207702173/62500000000000), (70903571379201/125000000000000)⟩⟩,
   [⟨⟨(19/56), (143/420)⟩, [strip285Cell0, strip285Cell1, strip285Cell2, strip285Cell3, strip285Cell4]⟩]⟩

theorem strip285Box0_checked : strip285Box0.check 18 = true := by decide +kernel

def strip285Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip285Box0, strip285Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
