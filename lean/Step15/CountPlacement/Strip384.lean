module

public import Step15.Cover.Strip384

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip384Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 0 (by decide +kernel)⟩

def strip384Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(16/35), (11/24)⟩, ⟨(-1/2), 0⟩, strip384From0.certified 1 (by decide +kernel)⟩

def strip384Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(16/35), (11/24)⟩, ⟨0, (1/2)⟩, strip384From0.certified 2 (by decide +kernel)⟩

def strip384Box0 : CountCover :=
  ⟨⟨⟨(16/35), (11/24)⟩, ⟨(-40717/50000), (68081/100000)⟩, (2877/100000), (19563/20000), (31061/100000), (17303/50000), (2607/100000), (2877/100000), (2425101829/2400000000), ⟨(622699849/1250000000), (5001818559/10000000000)⟩, ⟨(-203659046266803/500000000000000), (340528809315279/1000000000000000)⟩⟩,
   [⟨⟨(16/35), (11/24)⟩, [strip384Cell0, strip384Cell1, strip384Cell2]⟩]⟩

theorem strip384Box0_checked : strip384Box0.check 15 = true := by decide +kernel

def strip384Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip384Box0, strip384Box0_checked⟩]

end Sharp.Step15.CountPlacement
