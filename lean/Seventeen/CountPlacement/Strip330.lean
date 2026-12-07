module

public import Seventeen.Cover.Strip330

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip330Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 0 (by decide +kernel)⟩

def strip330Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 1 (by decide +kernel)⟩

def strip330Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 2 (by decide +kernel)⟩

def strip330Box0 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(-7769/6250), (94529/100000)⟩, (3981/50000), (3789/4000), (33393/100000), (5991/12500), (3981/50000), (1923/25000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (4934142503/10000000000)⟩, ⟨(-38333353105807/62500000000000), (466419556666087/1000000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell0, strip330Cell1, strip330Cell2]⟩]⟩

theorem strip330Box0_checked : strip330Box0.check 17 = true := by decide +kernel

def strip330Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip330Box0, strip330Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
