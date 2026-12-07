module

public import Eighteen.Cover.Strip358

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip358Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 0 (by decide +kernel)⟩

def strip358Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 1 (by decide +kernel)⟩

def strip358Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 2 (by decide +kernel)⟩

def strip358Box0 : CountCover :=
  ⟨⟨⟨(179/420), (359/840)⟩, ⟨(-49531/50000), (38923/50000)⟩, (4929/100000), (96857/100000), (30867/100000), (40069/100000), (2343/50000), (4929/100000), (288970379217/280000000000), ⟨(4945221473/10000000000), (4974583473/10000000000)⟩, ⟨(-246396094001163/500000000000000), (193625712519579/500000000000000)⟩⟩,
   [⟨⟨(179/420), (359/840)⟩, [strip358Cell0, strip358Cell1, strip358Cell2]⟩]⟩

theorem strip358Box0_checked : strip358Box0.check 18 = true := by decide +kernel

def strip358Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip358Box0, strip358Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
