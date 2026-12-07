module

public import Seventeen.Cover.Strip328

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip328Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 0 (by decide +kernel)⟩

def strip328Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(41/105), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 1 (by decide +kernel)⟩

def strip328Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 2 (by decide +kernel)⟩

def strip328Box0 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(-6301/5000), (47839/50000)⟩, (1641/20000), (23647/25000), (33591/100000), (24209/50000), (1641/20000), (7871/100000), (160862860469/150000000000), ⟨(4878570847/10000000000), (98608389/200000000)⟩, ⟨(-621331459089/1000000000000), (4717326721371/10000000000000)⟩⟩,
   [⟨⟨(41/105), (47/120)⟩, [strip328Cell0, strip328Cell1, strip328Cell2]⟩]⟩

theorem strip328Box0_checked : strip328Box0.check 17 = true := by decide +kernel

def strip328Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip328Box0, strip328Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
