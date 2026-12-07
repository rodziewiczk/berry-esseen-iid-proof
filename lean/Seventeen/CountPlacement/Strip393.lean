module

public import Seventeen.Cover.Strip393

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip393Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(131/280), (197/420)⟩, ⟨(-1/2), 0⟩, strip393From0.certified 0 (by decide +kernel)⟩

def strip393Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(131/280), (197/420)⟩, ⟨0, (1/2)⟩, strip393From0.certified 1 (by decide +kernel)⟩

def strip393Box0 : CountCover :=
  ⟨⟨⟨(131/280), (197/420)⟩, ⟨(-35121/50000), (60443/100000)⟩, (41/2500), (49427/50000), (14979/50000), (3819/12500), (301/20000), (41/2500), (352016415833/350000000000), ⟨(498965767/1000000000), (1953151/3906250)⟩, ⟨(-68596616271/195312500000), (118054305893/390625000000)⟩⟩,
   [⟨⟨(131/280), (197/420)⟩, [strip393Cell0, strip393Cell1]⟩]⟩

theorem strip393Box0_checked : strip393Box0.check 17 = true := by decide +kernel

def strip393Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip393Box0, strip393Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
