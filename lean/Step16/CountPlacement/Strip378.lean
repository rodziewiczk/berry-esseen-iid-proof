module

public import Step16.Cover.Strip378

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip378Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 0 (by decide +kernel)⟩

def strip378Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(9/20), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 1 (by decide +kernel)⟩

def strip378Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 2 (by decide +kernel)⟩

def strip378Box0 : CountCover :=
  ⟨⟨⟨(9/20), (379/840)⟩, ⟨(-42511/50000), (17463/25000)⟩, (1651/50000), (48819/50000), (6171/20000), (8929/25000), (189/6250), (1651/50000), (4260371963639/4200000000000), ⟨(994987437/2000000000), (4996812789/10000000000)⟩, ⟨(-212419508473179/500000000000000), (87259341734307/250000000000000)⟩⟩,
   [⟨⟨(9/20), (379/840)⟩, [strip378Cell0, strip378Cell1, strip378Cell2]⟩]⟩

theorem strip378Box0_checked : strip378Box0.check 16 = true := by decide +kernel

def strip378Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip378Box0, strip378Box0_checked⟩]

end Sharp.Step16.CountPlacement
