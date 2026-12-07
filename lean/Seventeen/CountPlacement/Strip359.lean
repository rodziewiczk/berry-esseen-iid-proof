module

public import Seventeen.Cover.Strip359

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip359Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 0 (by decide +kernel)⟩

def strip359Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 1 (by decide +kernel)⟩

def strip359Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 2 (by decide +kernel)⟩

def strip359Box0 : CountCover :=
  ⟨⟨⟨(359/840), (3/7)⟩, ⟨(-99923/100000), (19687/25000)⟩, (2513/50000), (96627/100000), (31321/100000), (10117/25000), (4761/100000), (2513/50000), (72168783643/70000000000), ⟨(2473491833/5000000000), (995699613/2000000000)⟩, ⟨(-99493292429799/200000000000000), (19602338281131/50000000000000)⟩⟩,
   [⟨⟨(359/840), (3/7)⟩, [strip359Cell0, strip359Cell1, strip359Cell2]⟩]⟩

theorem strip359Box0_checked : strip359Box0.check 17 = true := by decide +kernel

def strip359Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip359Box0, strip359Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
