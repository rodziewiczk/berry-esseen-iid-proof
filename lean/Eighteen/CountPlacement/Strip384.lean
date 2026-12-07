module

public import Eighteen.Cover.Strip384

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip384Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 0 (by decide +kernel)⟩

def strip384Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 1 (by decide +kernel)⟩

def strip384Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 2 (by decide +kernel)⟩

def strip384Box0 : CountCover :=
  ⟨⟨⟨(16/35), (11/24)⟩, ⟨(-38647/50000), (64473/100000)⟩, (2427/100000), (4921/5000), (7483/25000), (657/2000), (279/12500), (2427/100000), (2425101829/2400000000), ⟨(622699849/1250000000), (2498060359/5000000000)⟩, ⟨(-96542538694273/250000000000000), (161057445525807/500000000000000)⟩⟩,
   [⟨⟨(16/35), (11/24)⟩, [strip384Cell0, strip384Cell1, strip384Cell2]⟩]⟩

theorem strip384Box0_checked : strip384Box0.check 18 = true := by decide +kernel

def strip384Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip384Box0, strip384Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
