module

public import Eighteen.Cover.Strip282

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip282Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(47/140), (283/840)⟩, ⟨(1/4), (1/2)⟩, strip282From0.certified 0 (by decide +kernel)⟩

def strip282Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 1 (by decide +kernel)⟩

def strip282Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(47/140), (283/840)⟩, ⟨0, (1/4)⟩, strip282From0.certified 2 (by decide +kernel)⟩

def strip282Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(47/140), (283/840)⟩, ⟨(1/4), (1/2)⟩, strip282From0.certified 3 (by decide +kernel)⟩

def strip282Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 4 (by decide +kernel)⟩

def strip282Box0 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-80221/50000), (29979/25000)⟩, (13653/100000), (11551/12500), (38323/100000), (59869/100000), (13653/100000), (10757/100000), (98315052893/84000000000), ⟨(4722395621/10000000000), (2403044649/5000000000)⟩, ⟨(-192774644787429/250000000000000), (72040875532371/125000000000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell0, strip282Cell1, strip282Cell2, strip282Cell3, strip282Cell4]⟩]⟩

theorem strip282Box0_checked : strip282Box0.check 18 = true := by decide +kernel

def strip282Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip282Box0, strip282Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
