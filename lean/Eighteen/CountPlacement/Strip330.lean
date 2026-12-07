module

public import Eighteen.Cover.Strip330

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip330Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 0 (by decide +kernel)⟩

def strip330Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 1 (by decide +kernel)⟩

def strip330Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 2 (by decide +kernel)⟩

def strip330Cell3 : CountRectangle :=
  ⟨3, 8, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 3 (by decide +kernel)⟩

def strip330Box0 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(-121129/100000), (46003/50000)⟩, (7523/100000), (4763/5000), (6503/20000), (46927/100000), (7523/100000), (3641/50000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (197161269/400000000)⟩, ⟨(-23881947352701/40000000000000), (9070009857807/20000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell0, strip330Cell1, strip330Cell2, strip330Cell3]⟩]⟩

theorem strip330Box0_checked : strip330Box0.check 18 = true := by decide +kernel

def strip330Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip330Box0, strip330Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
