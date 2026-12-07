module

public import Seventeen.Cover.Strip311

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip311Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 0 (by decide +kernel)⟩

def strip311Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 1 (by decide +kernel)⟩

def strip311Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 2 (by decide +kernel)⟩

def strip311Box0 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(-140973/100000), (6623/6250)⟩, (10487/100000), (93379/100000), (17789/50000), (26433/50000), (10487/100000), (4693/50000), (386126994553/350000000000), ⟨(1207170887/2500000000), (4895285603/10000000000)⟩, ⟨(-690103097311719/1000000000000000), (32421476548669/62500000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell0, strip311Cell1, strip311Cell2]⟩]⟩

theorem strip311Box0_checked : strip311Box0.check 17 = true := by decide +kernel

def strip311Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip311Box0, strip311Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
