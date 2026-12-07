module

public import Step16.Cover.Strip384

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip384Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 0 (by decide +kernel)⟩

def strip384Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 1 (by decide +kernel)⟩

def strip384Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 2 (by decide +kernel)⟩

def strip384Box0 : CountCover :=
  ⟨⟨⟨(16/35), (11/24)⟩, ⟨(-4977/6250), (33253/50000)⟩, (537/20000), (98063/100000), (15293/50000), (4233/12500), (2449/100000), (537/20000), (2425101829/2400000000), ⟨(622699849/1250000000), (2499710053/5000000000)⟩, ⟨(-12441056933781/31250000000000), (83122858392409/250000000000000)⟩⟩,
   [⟨⟨(16/35), (11/24)⟩, [strip384Cell0, strip384Cell1, strip384Cell2]⟩]⟩

theorem strip384Box0_checked : strip384Box0.check 16 = true := by decide +kernel

def strip384Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip384Box0, strip384Box0_checked⟩]

end Sharp.Step16.CountPlacement
