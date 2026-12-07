module

public import Eighteen.Cover.Strip297

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip297Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 0 (by decide +kernel)⟩

def strip297Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(99/280), (149/420)⟩, ⟨0, (1/2)⟩, strip297From0.certified 1 (by decide +kernel)⟩

def strip297Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 2 (by decide +kernel)⟩

def strip297Box0 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-147243/100000), (110053/100000)⟩, (11401/100000), (93391/100000), (7171/20000), (27653/50000), (11401/100000), (1931/20000), (297475283369/262500000000), ⟨(4780781039/10000000000), (151567263/312500000)⟩, ⟨(-22317218505909/31250000000000), (16680431994939/31250000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell0, strip297Cell1, strip297Cell2]⟩]⟩

theorem strip297Box0_checked : strip297Box0.check 18 = true := by decide +kernel

def strip297Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip297Box0, strip297Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
