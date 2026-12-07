module

public import Step15.Cover.Strip311

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip311Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 0 (by decide +kernel)⟩

def strip311Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 1 (by decide +kernel)⟩

def strip311Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(311/840), (13/35)⟩, ⟨0, (1/4)⟩, strip311From0.certified 2 (by decide +kernel)⟩

def strip311Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(311/840), (13/35)⟩, ⟨(1/4), (1/2)⟩, strip311From0.certified 3 (by decide +kernel)⟩

def strip311Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 4 (by decide +kernel)⟩

def strip311Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 5 (by decide +kernel)⟩

def strip311Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 6 (by decide +kernel)⟩

def strip311Box0 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(-35243/25000), (-76753/100000)⟩, (2223/25000), (11707/12500), (35759/100000), (53133/100000), (2223/25000), (7963/100000), (386126994553/350000000000), ⟨(1207170887/2500000000), (978565047/2000000000)⟩, ⟨(-34487567951421/50000000000000), (-92653987089911/250000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell0, strip311Cell1]⟩]⟩

theorem strip311Box0_checked : strip311Box0.check 15 = true := by decide +kernel

def strip311Box1 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(-38377/50000), (40427/100000)⟩, (1613/12500), (90849/100000), (38909/100000), (57349/100000), (1613/12500), (2877/25000), (386126994553/350000000000), ⟨(1207170887/2500000000), (2460040927/5000000000)⟩, ⟨(-94408990655479/250000000000000), (99452074555829/500000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell2, strip311Cell3, strip311Cell4]⟩]⟩

theorem strip311Box1_checked : strip311Box1.check 15 = true := by decide +kernel

def strip311Box2 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(20213/50000), (100701/100000)⟩, (7313/100000), (47361/50000), (4233/12500), (51441/100000), (7313/100000), (3299/50000), (386126994553/350000000000), ⟨(1207170887/2500000000), (610257017/1250000000)⟩, ⟨(24400545138931/125000000000000), (61453491868917/125000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell5, strip311Cell6]⟩]⟩

theorem strip311Box2_checked : strip311Box2.check 15 = true := by decide +kernel

def strip311Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip311Box0, strip311Box0_checked⟩,
   ⟨strip311Box1, strip311Box1_checked⟩,
   ⟨strip311Box2, strip311Box2_checked⟩]

end Sharp.Step15.CountPlacement
