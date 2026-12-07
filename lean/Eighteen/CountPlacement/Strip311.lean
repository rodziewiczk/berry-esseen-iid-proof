module

public import Eighteen.Cover.Strip311

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip311Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 0 (by decide +kernel)⟩

def strip311Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 1 (by decide +kernel)⟩

def strip311Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 2 (by decide +kernel)⟩

def strip311Box0 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(-67949/50000), (101963/100000)⟩, (9637/100000), (18841/20000), (4271/12500), (25679/50000), (9637/100000), (8659/100000), (386126994553/350000000000), ⟨(1207170887/2500000000), (2443477423/5000000000)⟩, ⟨(-166031847415427/250000000000000), (249144288481349/500000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell0, strip311Cell1, strip311Cell2]⟩]⟩

theorem strip311Box0_checked : strip311Box0.check 18 = true := by decide +kernel

def strip311Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip311Box0, strip311Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
