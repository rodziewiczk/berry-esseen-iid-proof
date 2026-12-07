module

public import Step16.Cover.Strip327

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip327Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(109/280), (41/105)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 0 (by decide +kernel)⟩

def strip327Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 1 (by decide +kernel)⟩

def strip327Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(109/280), (41/105)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 2 (by decide +kernel)⟩

def strip327Box0 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(-132767/100000), (100951/100000)⟩, (9167/100000), (93677/100000), (35253/100000), (10069/20000), (9167/100000), (8721/100000), (563884889/525000000), ⟨(975176593/2000000000), (617117683/1250000000)⟩, ⟨(-81932863418861/125000000000000), (62298647216533/125000000000000)⟩⟩,
   [⟨⟨(109/280), (41/105)⟩, [strip327Cell0, strip327Cell1, strip327Cell2]⟩]⟩

theorem strip327Box0_checked : strip327Box0.check 16 = true := by decide +kernel

def strip327Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip327Box0, strip327Box0_checked⟩]

end Sharp.Step16.CountPlacement
