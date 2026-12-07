module

public import Step16.Cover.Strip343

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip343Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 0 (by decide +kernel)⟩

def strip343Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 1 (by decide +kernel)⟩

def strip343Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 2 (by decide +kernel)⟩

def strip343Box0 : CountCover :=
  ⟨⟨⟨(49/120), (43/105)⟩, ⟨(-58181/50000), (89797/100000)⟩, (6893/100000), (47537/50000), (16597/50000), (22819/50000), (6827/100000), (6893/100000), (1102582540849/1050000000000), ⟨(2457627017/5000000000), (310066893/625000000)⟩, ⟨(-18040001901633/31250000000000), (27843076790721/62500000000000)⟩⟩,
   [⟨⟨(49/120), (43/105)⟩, [strip343Cell0, strip343Cell1, strip343Cell2]⟩]⟩

theorem strip343Box0_checked : strip343Box0.check 16 = true := by decide +kernel

def strip343Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip343Box0, strip343Box0_checked⟩]

end Sharp.Step16.CountPlacement
