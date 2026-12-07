module

public import Seventeen.Cover.Strip331

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip331Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 0 (by decide +kernel)⟩

def strip331Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 1 (by decide +kernel)⟩

def strip331Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 2 (by decide +kernel)⟩

def strip331Box0 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(-24687/20000), (46973/50000)⟩, (7837/100000), (94793/100000), (33327/100000), (9533/20000), (7837/100000), (3799/50000), (373658984057/350000000000), ⟨(977290321/2000000000), (4935939053/10000000000)⟩, ⟨(-121853527401411/200000000000000), (231855865136569/500000000000000)⟩⟩,
   [⟨⟨(331/840), (83/210)⟩, [strip331Cell0, strip331Cell1, strip331Cell2]⟩]⟩

theorem strip331Box0_checked : strip331Box0.check 17 = true := by decide +kernel

def strip331Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip331Box0, strip331Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
