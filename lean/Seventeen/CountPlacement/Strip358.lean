module

public import Seventeen.Cover.Strip358

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip358Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 0 (by decide +kernel)⟩

def strip358Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 1 (by decide +kernel)⟩

def strip358Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 2 (by decide +kernel)⟩

def strip358Box0 : CountCover :=
  ⟨⟨⟨(179/420), (359/840)⟩, ⟨(-2519/2500), (79279/100000)⟩, (2561/50000), (48281/50000), (15693/50000), (20369/50000), (4863/100000), (2561/50000), (288970379217/280000000000), ⟨(4945221473/10000000000), (4977342817/10000000000)⟩, ⟨(-12537926556023/25000000000000), (394598761188943/1000000000000000)⟩⟩,
   [⟨⟨(179/420), (359/840)⟩, [strip358Cell0, strip358Cell1, strip358Cell2]⟩]⟩

theorem strip358Box0_checked : strip358Box0.check 17 = true := by decide +kernel

def strip358Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip358Box0, strip358Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
