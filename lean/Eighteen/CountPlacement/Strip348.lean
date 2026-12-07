module

public import Eighteen.Cover.Strip348

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip348Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 0 (by decide +kernel)⟩

def strip348Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 1 (by decide +kernel)⟩

def strip348Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 2 (by decide +kernel)⟩

def strip348Box0 : CountCover :=
  ⟨⟨⟨(29/70), (349/840)⟩, ⟨(-21399/20000), (41447/50000)⟩, (5817/100000), (48139/50000), (31389/100000), (42589/100000), (5671/100000), (5817/100000), (876621195139/840000000000), ⟨(4925982757/10000000000), (4960719629/10000000000)⟩, ⟨(-106154439340971/200000000000000), (205606946463163/500000000000000)⟩⟩,
   [⟨⟨(29/70), (349/840)⟩, [strip348Cell0, strip348Cell1, strip348Cell2]⟩]⟩

theorem strip348Box0_checked : strip348Box0.check 18 = true := by decide +kernel

def strip348Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip348Box0, strip348Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
