module

public import Step16.Cover.Strip355

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip355Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 0 (by decide +kernel)⟩

def strip355Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 1 (by decide +kernel)⟩

def strip355Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 2 (by decide +kernel)⟩

def strip355Box0 : CountCover :=
  ⟨⟨⟨(71/168), (89/210)⟩, ⟨(-105523/100000), (82807/100000)⟩, (1419/25000), (47989/50000), (32197/100000), (42357/100000), (5423/100000), (1419/25000), (2174152015267/2100000000000), ⟨(617469873/1250000000), (31108587/62500000)⟩, ⟨(-3282671426001/6250000000000), (2576008763709/6250000000000)⟩⟩,
   [⟨⟨(71/168), (89/210)⟩, [strip355Cell0, strip355Cell1, strip355Cell2]⟩]⟩

theorem strip355Box0_checked : strip355Box0.check 16 = true := by decide +kernel

def strip355Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip355Box0, strip355Box0_checked⟩]

end Sharp.Step16.CountPlacement
