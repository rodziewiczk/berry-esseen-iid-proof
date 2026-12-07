module

public import Eighteen.Cover.Strip312

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip312Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 0 (by decide +kernel)⟩

def strip312Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 1 (by decide +kernel)⟩

def strip312Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 2 (by decide +kernel)⟩

def strip312Box0 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(-67549/50000), (20281/20000)⟩, (9519/100000), (94261/100000), (17023/50000), (51111/100000), (9519/100000), (1717/20000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (4889401051/10000000000)⟩, ⟨(-330274151593999/500000000000000), (99161942715331/200000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell0, strip312Cell1, strip312Cell2]⟩]⟩

theorem strip312Box0_checked : strip312Box0.check 18 = true := by decide +kernel

def strip312Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip312Box0, strip312Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
