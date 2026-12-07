module

public import Seventeen.Cover.Strip338

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip338Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 0 (by decide +kernel)⟩

def strip338Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 1 (by decide +kernel)⟩

def strip338Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 2 (by decide +kernel)⟩

def strip338Box0 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(-58761/50000), (90059/100000)⟩, (3509/50000), (95259/100000), (16361/50000), (11479/25000), (3509/50000), (218/3125), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (2474013773/5000000000)⟩, ⟨(-145375523315253/250000000000000), (222807206382607/500000000000000)⟩⟩,
   [⟨⟨(169/420), (113/280)⟩, [strip338Cell0, strip338Cell1, strip338Cell2]⟩]⟩

theorem strip338Box0_checked : strip338Box0.check 17 = true := by decide +kernel

def strip338Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip338Box0, strip338Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
