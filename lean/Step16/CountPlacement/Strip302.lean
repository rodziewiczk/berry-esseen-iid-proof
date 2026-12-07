module

public import Step16.Cover.Strip302

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip302Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(151/420), (101/280)⟩, ⟨0, (1/2)⟩, strip302From0.certified 0 (by decide +kernel)⟩

def strip302Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(151/420), (101/280)⟩, ⟨(-3/4), (-1/2)⟩, strip302From0.certified 1 (by decide +kernel)⟩

def strip302Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 2 (by decide +kernel)⟩

def strip302Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 3 (by decide +kernel)⟩

def strip302Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(151/420), (101/280)⟩, ⟨0, (1/2)⟩, strip302From0.certified 4 (by decide +kernel)⟩

def strip302Box0 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-151863/100000), (-75421/100000)⟩, (547/5000), (18583/20000), (7507/20000), (28213/50000), (547/5000), (1883/20000), (448806594761/400000000000), ⟨(4798608547/10000000000), (4872750659/10000000000)⟩, ⟨(-739990533327717/1000000000000000), (-361915855223287/1000000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell0]⟩]⟩

theorem strip302Box0_checked : strip302Box0.check 16 = true := by decide +kernel

def strip302Box1 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-37711/50000), (37339/100000)⟩, (3507/25000), (90883/100000), (9831/25000), (589/1000), (3507/25000), (12029/100000), (448806594761/400000000000), ⟨(4798608547/10000000000), (4892514587/10000000000)⟩, ⟨(-184501617590357/500000000000000), (182681602163993/1000000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell1, strip302Cell2]⟩]⟩

theorem strip302Box1_checked : strip302Box1.check 16 = true := by decide +kernel

def strip302Box2 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(18669/50000), (4101/4000)⟩, (7787/100000), (94811/100000), (33691/100000), (26339/50000), (7787/100000), (1699/25000), (448806594761/400000000000), ⟨(4798608547/10000000000), (4852487659/10000000000)⟩, ⟨(89585222963943/500000000000000), (19900051889559/40000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell3, strip302Cell4]⟩]⟩

theorem strip302Box2_checked : strip302Box2.check 16 = true := by decide +kernel

def strip302Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip302Box0, strip302Box0_checked⟩,
   ⟨strip302Box1, strip302Box1_checked⟩,
   ⟨strip302Box2, strip302Box2_checked⟩]

end Sharp.Step16.CountPlacement
