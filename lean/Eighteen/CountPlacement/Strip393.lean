module

public import Eighteen.Cover.Strip393

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip393Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(131/280), (197/420)⟩, ⟨0, (1/2)⟩, strip393From0.certified 0 (by decide +kernel)⟩

def strip393Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(131/280), (197/420)⟩, ⟨(-1/2), 0⟩, strip393From0.certified 1 (by decide +kernel)⟩

def strip393Box0 : CountCover :=
  ⟨⟨⟨(131/280), (197/420)⟩, ⟨(-17337/25000), (7457/12500)⟩, (1533/100000), (98981/100000), (29717/100000), (603/2000), (1413/100000), (1533/100000), (352016415833/350000000000), ⟨(498965767/1000000000), (999787211/2000000000)⟩, ⟨(-17333310877107/50000000000000), (7455413232427/25000000000000)⟩⟩,
   [⟨⟨(131/280), (197/420)⟩, [strip393Cell0, strip393Cell1]⟩]⟩

theorem strip393Box0_checked : strip393Box0.check 18 = true := by decide +kernel

def strip393Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip393Box0, strip393Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
