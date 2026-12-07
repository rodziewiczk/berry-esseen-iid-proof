module

public import Step16.Cover.Strip331

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip331Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 0 (by decide +kernel)⟩

def strip331Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 1 (by decide +kernel)⟩

def strip331Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 2 (by decide +kernel)⟩

def strip331Box0 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(-128017/100000), (6101/6250)⟩, (8469/100000), (94079/100000), (4317/12500), (24519/50000), (8469/100000), (8197/100000), (373658984057/350000000000), ⟨(977290321/2000000000), (2471427059/5000000000)⟩, ⟨(-316384677812003/500000000000000), (15078176486959/31250000000000)⟩⟩,
   [⟨⟨(331/840), (83/210)⟩, [strip331Cell0, strip331Cell1, strip331Cell2]⟩]⟩

theorem strip331Box0_checked : strip331Box0.check 16 = true := by decide +kernel

def strip331Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip331Box0, strip331Box0_checked⟩]

end Sharp.Step16.CountPlacement
