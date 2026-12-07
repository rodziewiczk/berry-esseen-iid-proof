module

public import Step16.Cover.Strip338

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip338Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 0 (by decide +kernel)⟩

def strip338Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 1 (by decide +kernel)⟩

def strip338Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 2 (by decide +kernel)⟩

def strip338Box0 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(-4841/4000), (92873/100000)⟩, (7467/100000), (94679/100000), (33667/100000), (23513/50000), (7467/100000), (7411/100000), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (495346753/1000000000)⟩, ⟨(-2397973631273/4000000000000), (46004338991369/100000000000000)⟩⟩,
   [⟨⟨(169/420), (113/280)⟩, [strip338Cell0, strip338Cell1, strip338Cell2]⟩]⟩

theorem strip338Box0_checked : strip338Box0.check 16 = true := by decide +kernel

def strip338Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip338Box0, strip338Box0_checked⟩]

end Sharp.Step16.CountPlacement
