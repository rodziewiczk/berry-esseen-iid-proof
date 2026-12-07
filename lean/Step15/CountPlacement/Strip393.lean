module

public import Step15.Cover.Strip393

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip393Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(131/280), (197/420)⟩, ⟨(-1/2), 0⟩, strip393From0.certified 0 (by decide +kernel)⟩

def strip393Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(131/280), (197/420)⟩, ⟨0, (1/2)⟩, strip393From0.certified 1 (by decide +kernel)⟩

def strip393Box0 : CountCover :=
  ⟨⟨⟨(131/280), (197/420)⟩, ⟨(-72739/100000), (31329/50000)⟩, (479/25000), (9851/10000), (6123/20000), (15813/50000), (87/5000), (479/25000), (352016415833/350000000000), ⟨(498965767/1000000000), (625398977/1250000000)⟩, ⟨(-45490896188003/125000000000000), (19593124550433/62500000000000)⟩⟩,
   [⟨⟨(131/280), (197/420)⟩, [strip393Cell0, strip393Cell1]⟩]⟩

theorem strip393Box0_checked : strip393Box0.check 15 = true := by decide +kernel

def strip393Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip393Box0, strip393Box0_checked⟩]

end Sharp.Step15.CountPlacement
