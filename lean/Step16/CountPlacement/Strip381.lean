module

public import Step16.Cover.Strip381

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip381Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(127/280), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 0 (by decide +kernel)⟩

def strip381Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 1 (by decide +kernel)⟩

def strip381Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(127/280), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 2 (by decide +kernel)⟩

def strip381Box0 : CountCover :=
  ⟨⟨⟨(127/280), (191/420)⟩, ⟨(-41169/50000), (34091/50000)⟩, (1497/50000), (97851/100000), (30729/100000), (17401/50000), (1367/50000), (1497/50000), (4251819283849/4200000000000), ⟨(4978397209/10000000000), (4998247341/10000000000)⟩, ⟨(-205772844781629/500000000000000), (170395250102031/500000000000000)⟩⟩,
   [⟨⟨(127/280), (191/420)⟩, [strip381Cell0, strip381Cell1, strip381Cell2]⟩]⟩

theorem strip381Box0_checked : strip381Box0.check 16 = true := by decide +kernel

def strip381Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip381Box0, strip381Box0_checked⟩]

end Sharp.Step16.CountPlacement
