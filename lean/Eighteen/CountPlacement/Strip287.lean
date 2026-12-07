module

public import Eighteen.Cover.Strip287

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip287Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/120), (12/35)⟩, ⟨(1/4), (1/2)⟩, strip287From0.certified 0 (by decide +kernel)⟩

def strip287Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 1 (by decide +kernel)⟩

def strip287Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(41/120), (12/35)⟩, ⟨0, (1/4)⟩, strip287From0.certified 2 (by decide +kernel)⟩

def strip287Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(41/120), (12/35)⟩, ⟨(1/4), (1/2)⟩, strip287From0.certified 3 (by decide +kernel)⟩

def strip287Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 4 (by decide +kernel)⟩

def strip287Box0 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-155821/100000), (29101/25000)⟩, (6421/50000), (2319/2500), (37421/100000), (29147/50000), (6421/50000), (10367/100000), (101274598903/87500000000), ⟨(189707377/400000000), (4821209049/10000000000)⟩, ⟨(-751245615224229/1000000000000000), (140302004534949/250000000000000)⟩⟩,
   [⟨⟨(41/120), (12/35)⟩, [strip287Cell0, strip287Cell1, strip287Cell2, strip287Cell3, strip287Cell4]⟩]⟩

theorem strip287Box0_checked : strip287Box0.check 18 = true := by decide +kernel

def strip287Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip287Box0, strip287Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
