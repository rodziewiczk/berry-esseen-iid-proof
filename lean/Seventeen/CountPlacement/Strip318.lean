module

public import Seventeen.Cover.Strip318

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip318Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 0 (by decide +kernel)⟩

def strip318Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 1 (by decide +kernel)⟩

def strip318Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 2 (by decide +kernel)⟩

def strip318Box0 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(-67311/50000), (25379/25000)⟩, (9487/100000), (46949/50000), (34641/100000), (6369/12500), (9487/100000), (4371/50000), (610293156747/560000000000), ⟨(60628879/125000000), (2455215819/5000000000)⟩, ⟨(-165263031992709/250000000000000), (62310922270401/125000000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell0, strip318Cell1, strip318Cell2]⟩]⟩

theorem strip318Box0_checked : strip318Box0.check 17 = true := by decide +kernel

def strip318Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip318Box0, strip318Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
