module

public import Seventeen.Cover.Strip381

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip381Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 0 (by decide +kernel)⟩

def strip381Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(127/280), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 1 (by decide +kernel)⟩

def strip381Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 2 (by decide +kernel)⟩

def strip381Box0 : CountCover :=
  ⟨⟨⟨(127/280), (191/420)⟩, ⟨(-5061/6250), (33499/50000)⟩, (569/20000), (98061/100000), (30341/100000), (34213/100000), (261/10000), (569/20000), (4251819283849/4200000000000), ⟨(4978397209/10000000000), (99925381/200000000)⟩, ⟨(-505722353241/1250000000000), (3347400338119/10000000000000)⟩⟩,
   [⟨⟨(127/280), (191/420)⟩, [strip381Cell0, strip381Cell1, strip381Cell2]⟩]⟩

theorem strip381Box0_checked : strip381Box0.check 17 = true := by decide +kernel

def strip381Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip381Box0, strip381Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
