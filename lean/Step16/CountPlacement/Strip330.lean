module

public import Step16.Cover.Strip330

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip330Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 0 (by decide +kernel)⟩

def strip330Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(11/28), (331/840)⟩, ⟨0, (1/2)⟩, strip330From0.certified 1 (by decide +kernel)⟩

def strip330Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/28), (331/840)⟩, ⟨(-1/2), 0⟩, strip330From0.certified 2 (by decide +kernel)⟩

def strip330Box0 : CountCover :=
  ⟨⟨⟨(11/28), (331/840)⟩, ⟨(-129081/100000), (19669/20000)⟩, (539/6250), (23497/25000), (17347/50000), (1541/3125), (539/6250), (8311/100000), (8981149495949/8400000000000), ⟨(2441927559/5000000000), (2470648159/5000000000)⟩, ⟨(-318913735011879/500000000000000), (48595178639371/100000000000000)⟩⟩,
   [⟨⟨(11/28), (331/840)⟩, [strip330Cell0, strip330Cell1, strip330Cell2]⟩]⟩

theorem strip330Box0_checked : strip330Box0.check 16 = true := by decide +kernel

def strip330Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip330Box0, strip330Box0_checked⟩]

end Sharp.Step16.CountPlacement
