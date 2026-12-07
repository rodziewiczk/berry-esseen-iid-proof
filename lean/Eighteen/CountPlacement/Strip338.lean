module

public import Eighteen.Cover.Strip338

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip338Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 0 (by decide +kernel)⟩

def strip338Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 1 (by decide +kernel)⟩

def strip338Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 2 (by decide +kernel)⟩

def strip338Box0 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(-28717/25000), (17587/20000)⟩, (1337/20000), (95709/100000), (31951/100000), (22509/50000), (1337/20000), (133/2000), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (4943838787/10000000000)⟩, ⟨(-141972218446279/250000000000000), (86947292746969/200000000000000)⟩⟩,
   [⟨⟨(169/420), (113/280)⟩, [strip338Cell0, strip338Cell1, strip338Cell2]⟩]⟩

theorem strip338Box0_checked : strip338Box0.check 18 = true := by decide +kernel

def strip338Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip338Box0, strip338Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
