module

public import Seventeen.Cover.Strip305

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip305Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(61/168), (51/140)⟩, ⟨0, (1/2)⟩, strip305From0.certified 0 (by decide +kernel)⟩

def strip305Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 1 (by decide +kernel)⟩

def strip305Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(61/168), (51/140)⟩, ⟨0, (1/2)⟩, strip305From0.certified 2 (by decide +kernel)⟩

def strip305Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 3 (by decide +kernel)⟩

def strip305Box0 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(-73431/50000), (27551/25000)⟩, (358/3125), (92887/100000), (7309/20000), (27429/50000), (358/3125), (312/3125), (780887031541/700000000000), ⟨(4808919693/10000000000), (2440903809/5000000000)⟩, ⟨(-179238007598679/250000000000000), (67249340841759/125000000000000)⟩⟩,
   [⟨⟨(61/168), (51/140)⟩, [strip305Cell0, strip305Cell1, strip305Cell2, strip305Cell3]⟩]⟩

theorem strip305Box0_checked : strip305Box0.check 17 = true := by decide +kernel

def strip305Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip305Box0, strip305Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
