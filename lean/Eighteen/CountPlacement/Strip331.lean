module

public import Eighteen.Cover.Strip331

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip331Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(331/840), (591136113639773/1500000000000000)⟩, ⟨0, (1/2)⟩, strip331From0.certified 0 (by decide +kernel)⟩

def strip331Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 1 (by decide +kernel)⟩

def strip331Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 2 (by decide +kernel)⟩

def strip331Cell3 : CountRectangle :=
  ⟨3, 8, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 3 (by decide +kernel)⟩

def strip331Box0 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(-30097/25000), (22883/25000)⟩, (7421/100000), (95313/100000), (8113/25000), (46723/100000), (7421/100000), (451/6250), (373658984057/350000000000), ⟨(977290321/2000000000), (4931001127/10000000000)⟩, ⟨(-148408340919319/250000000000000), (112836098789141/250000000000000)⟩⟩,
   [⟨⟨(331/840), (591136113639773/1500000000000000)⟩, [strip331Cell0, strip331Cell1, strip331Cell2, strip331Cell3]⟩,
    ⟨⟨(591136113639773/1500000000000000), (83/210)⟩, [strip331Cell1, strip331Cell2, strip331Cell3]⟩]⟩

theorem strip331Box0_checked : strip331Box0.check 18 = true := by decide +kernel

def strip331Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip331Box0, strip331Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
