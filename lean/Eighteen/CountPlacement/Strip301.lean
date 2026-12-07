module

public import Eighteen.Cover.Strip301

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip301Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 0 (by decide +kernel)⟩

def strip301Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(43/120), (151/420)⟩, ⟨0, (1/2)⟩, strip301From0.certified 1 (by decide +kernel)⟩

def strip301Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 2 (by decide +kernel)⟩

def strip301Box0 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-71977/50000), (13459/12500)⟩, (10877/100000), (23407/25000), (35311/100000), (54139/100000), (10877/100000), (4687/50000), (168632359199/150000000000), ⟨(239755373/500000000), (1215291163/2500000000)⟩, ⟨(-87473012039251/125000000000000), (16356603762817/31250000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell0, strip301Cell1, strip301Cell2]⟩]⟩

theorem strip301Box0_checked : strip301Box0.check 18 = true := by decide +kernel

def strip301Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip301Box0, strip301Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
