module

public import Seventeen.Cover.Strip395

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip395Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(79/168), (33/70)⟩, ⟨(-1/2), 0⟩, strip395From0.certified 0 (by decide +kernel)⟩

def strip395Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(79/168), (33/70)⟩, ⟨0, (1/2)⟩, strip395From0.certified 1 (by decide +kernel)⟩

def strip395Box0 : CountCover :=
  ⟨⟨⟨(79/168), (33/70)⟩, ⟨(-68403/100000), (59329/100000)⟩, (1441/100000), (98987/100000), (299/1000), (2991/10000), (663/50000), (1441/100000), (351717559419/350000000000), ⟨(499113443/1000000000), (1250078299/2500000000)⟩, ⟨(-85509105886497/250000000000000), (74165895401371/250000000000000)⟩⟩,
   [⟨⟨(79/168), (33/70)⟩, [strip395Cell0, strip395Cell1]⟩]⟩

theorem strip395Box0_checked : strip395Box0.check 17 = true := by decide +kernel

def strip395Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip395Box0, strip395Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
