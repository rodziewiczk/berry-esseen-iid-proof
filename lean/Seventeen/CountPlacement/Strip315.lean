module

public import Seventeen.Cover.Strip315

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip315Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 0 (by decide +kernel)⟩

def strip315Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 1 (by decide +kernel)⟩

def strip315Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 2 (by decide +kernel)⟩

def strip315Box0 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(-137263/100000), (6459/6250)⟩, (4949/50000), (93683/100000), (35021/100000), (51657/100000), (4949/50000), (2251/25000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (4904014221/10000000000)⟩, ⟨(-673139704017123/1000000000000000), (31675027853439/62500000000000)⟩⟩,
   [⟨⟨(3/8), (79/210)⟩, [strip315Cell0, strip315Cell1, strip315Cell2]⟩]⟩

theorem strip315Box0_checked : strip315Box0.check 17 = true := by decide +kernel

def strip315Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip315Box0, strip315Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
