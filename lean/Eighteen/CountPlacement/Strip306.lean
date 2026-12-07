module

public import Eighteen.Cover.Strip306

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip306Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 0 (by decide +kernel)⟩

def strip306Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(51/140), (307/840)⟩, ⟨0, (1/2)⟩, strip306From0.certified 1 (by decide +kernel)⟩

def strip306Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 2 (by decide +kernel)⟩

def strip306Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(51/140), (307/840)⟩, ⟨0, (1/2)⟩, strip306From0.certified 3 (by decide +kernel)⟩

def strip306Box0 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(-139907/100000), (104783/100000)⟩, (2561/25000), (46959/50000), (34699/100000), (211/400), (2561/25000), (451/5000), (779409913503/700000000000), ⟨(1203073233/2500000000), (1218591543/2500000000)⟩, ⟨(-170489487006501/250000000000000), (127687677650169/250000000000000)⟩⟩,
   [⟨⟨(51/140), (307/840)⟩, [strip306Cell0, strip306Cell1, strip306Cell2, strip306Cell3]⟩]⟩

theorem strip306Box0_checked : strip306Box0.check 18 = true := by decide +kernel

def strip306Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip306Box0, strip306Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
