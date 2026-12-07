module

public import Eighteen.Cover.Strip381

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip381Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(127/280), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 0 (by decide +kernel)⟩

def strip381Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 1 (by decide +kernel)⟩

def strip381Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(8170096605391291/18000000000000000), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 2 (by decide +kernel)⟩

def strip381Box0 : CountCover :=
  ⟨⟨⟨(127/280), (191/420)⟩, ⟨(-39939/50000), (66051/100000)⟩, (1363/50000), (19647/20000), (30023/100000), (1054/3125), (627/25000), (1363/50000), (4251819283849/4200000000000), ⟨(4978397209/10000000000), (4994676759/10000000000)⟩, ⟨(-199482395077701/500000000000000), (329903394608709/1000000000000000)⟩⟩,
   [⟨⟨(127/280), (8170096605391291/18000000000000000)⟩, [strip381Cell0, strip381Cell1]⟩,
    ⟨⟨(8170096605391291/18000000000000000), (191/420)⟩, [strip381Cell0, strip381Cell1, strip381Cell2]⟩]⟩

theorem strip381Box0_checked : strip381Box0.check 18 = true := by decide +kernel

def strip381Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip381Box0, strip381Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
