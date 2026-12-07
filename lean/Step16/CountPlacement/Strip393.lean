module

public import Step16.Cover.Strip393

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip393Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(131/280), (197/420)⟩, ⟨0, (1/2)⟩, strip393From0.certified 0 (by decide +kernel)⟩

def strip393Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(131/280), (197/420)⟩, ⟨(-1/2), 0⟩, strip393From0.certified 1 (by decide +kernel)⟩

def strip393Box0 : CountCover :=
  ⟨⟨⟨(131/280), (197/420)⟩, ⟨(-71341/100000), (12283/20000)⟩, (441/25000), (987/1000), (30249/100000), (7757/25000), (1611/100000), (441/25000), (352016415833/350000000000), ⟨(498965767/1000000000), (5001444293/10000000000)⟩, ⟨(-356808037306913/1000000000000000), (61432740250919/200000000000000)⟩⟩,
   [⟨⟨(131/280), (197/420)⟩, [strip393Cell0, strip393Cell1]⟩]⟩

theorem strip393Box0_checked : strip393Box0.check 16 = true := by decide +kernel

def strip393Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip393Box0, strip393Box0_checked⟩]

end Sharp.Step16.CountPlacement
