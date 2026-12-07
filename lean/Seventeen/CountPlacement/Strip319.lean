module

public import Seventeen.Cover.Strip319

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip319Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 0 (by decide +kernel)⟩

def strip319Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(319/840), (8/21)⟩, ⟨0, (1/2)⟩, strip319From0.certified 1 (by decide +kernel)⟩

def strip319Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 2 (by decide +kernel)⟩

def strip319Box0 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(-66869/50000), (12613/12500)⟩, (9353/100000), (9397/10000), (34551/100000), (6337/12500), (9353/100000), (8651/100000), (76158432473/70000000000), ⟨(4853275187/10000000000), (4912529177/10000000000)⟩, ⟨(-328495913536813/500000000000000), (61961730509501/125000000000000)⟩⟩,
   [⟨⟨(319/840), (8/21)⟩, [strip319Cell0, strip319Cell1, strip319Cell2]⟩]⟩

theorem strip319Box0_checked : strip319Box0.check 17 = true := by decide +kernel

def strip319Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip319Box0, strip319Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
