module

public import Eighteen.Cover.Strip315

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip315Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 0 (by decide +kernel)⟩

def strip315Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 1 (by decide +kernel)⟩

def strip315Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 2 (by decide +kernel)⟩

def strip315Box0 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(-16601/12500), (99841/100000)⟩, (9179/100000), (3777/4000), (33779/100000), (50447/100000), (9179/100000), (2097/25000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (979327619/2000000000)⟩, ⟨(-16257817803019/25000000000000), (97777048808579/200000000000000)⟩⟩,
   [⟨⟨(3/8), (79/210)⟩, [strip315Cell0, strip315Cell1, strip315Cell2]⟩]⟩

theorem strip315Box0_checked : strip315Box0.check 18 = true := by decide +kernel

def strip315Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip315Box0, strip315Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
