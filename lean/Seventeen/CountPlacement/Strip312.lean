module

public import Seventeen.Cover.Strip312

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip312Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 0 (by decide +kernel)⟩

def strip312Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 1 (by decide +kernel)⟩

def strip312Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 2 (by decide +kernel)⟩

def strip312Box0 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(-70013/50000), (105293/100000)⟩, (323/3125), (93457/100000), (7087/20000), (52567/100000), (323/3125), (1161/12500), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (2448745051/5000000000)⟩, ⟨(-171443987255663/250000000000000), (257835712654943/500000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell0, strip312Cell1, strip312Cell2]⟩]⟩

theorem strip312Box0_checked : strip312Box0.check 17 = true := by decide +kernel

def strip312Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip312Box0, strip312Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
