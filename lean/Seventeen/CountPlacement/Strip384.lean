module

public import Seventeen.Cover.Strip384

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip384Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 0 (by decide +kernel)⟩

def strip384Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 1 (by decide +kernel)⟩

def strip384Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 2 (by decide +kernel)⟩

def strip384Box0 : CountCover :=
  ⟨⟨⟨(16/35), (11/24)⟩, ⟨(-3917/5000), (3269/5000)⟩, (2543/100000), (98259/100000), (1209/4000), (33311/100000), (233/10000), (2543/100000), (2425101829/2400000000), ⟨(622699849/1250000000), (312349821/625000000)⟩, ⟨(-1223474248857/3125000000000), (1021071564849/3125000000000)⟩⟩,
   [⟨⟨(16/35), (11/24)⟩, [strip384Cell0, strip384Cell1, strip384Cell2]⟩]⟩

theorem strip384Box0_checked : strip384Box0.check 17 = true := by decide +kernel

def strip384Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip384Box0, strip384Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
