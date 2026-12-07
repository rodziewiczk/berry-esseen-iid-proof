module

public import Eighteen.Cover.Strip352

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip352Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(44/105), (353/840)⟩, ⟨0, (1/2)⟩, strip352From0.certified 0 (by decide +kernel)⟩

def strip352Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 1 (by decide +kernel)⟩

def strip352Box0 : CountCover :=
  ⟨⟨⟨(44/105), (353/840)⟩, ⟨(-103829/100000), (80857/100000)⟩, (2731/50000), (9651/10000), (7791/25000), (20801/50000), (527/10000), (2731/50000), (1090687493407/1050000000000), ⟨(4934031941/10000000000), (1241653341/2500000000)⟩, ⟨(-128919624742689/250000000000000), (100396364193237/250000000000000)⟩⟩,
   [⟨⟨(44/105), (353/840)⟩, [strip352Cell0, strip352Cell1]⟩]⟩

theorem strip352Box0_checked : strip352Box0.check 18 = true := by decide +kernel

def strip352Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip352Box0, strip352Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
