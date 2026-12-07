module

public import Step15.Cover.Strip307

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip307Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 0 (by decide +kernel)⟩

def strip307Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(307/840), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 1 (by decide +kernel)⟩

def strip307Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(307/840), (11/30)⟩, ⟨0, (1/8)⟩, strip307From0.certified 2 (by decide +kernel)⟩

def strip307Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(307/840), (41/112)⟩, ⟨(1/8), (3/16)⟩, strip307From0.certified 3 (by decide +kernel)⟩

def strip307Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/112), (11/30)⟩, ⟨(1/8), (3/16)⟩, strip307From0.certified 4 (by decide +kernel)⟩

def strip307Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(307/840), (11/30)⟩, ⟨(3/16), (1/4)⟩, strip307From0.certified 5 (by decide +kernel)⟩

def strip307Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(307/840), (11/30)⟩, ⟨(1/4), (1/2)⟩, strip307From0.certified 6 (by decide +kernel)⟩

def strip307Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 7 (by decide +kernel)⟩

def strip307Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 8 (by decide +kernel)⟩

def strip307Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(8590750328113/23437500000000), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 9 (by decide +kernel)⟩

def strip307Box0 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(-73129/50000), (-76753/100000)⟩, (2533/25000), (46433/50000), (7413/20000), (2207/4000), (2533/25000), (1781/20000), (333406371569/300000000000), ⟨(2407817189/5000000000), (3910821/8000000)⟩, ⟨(-285994428909/400000000000), (-184807192707317/500000000000000)⟩⟩,
   [⟨⟨(307/840), (11/30)⟩, [strip307Cell0, strip307Cell1]⟩]⟩

theorem strip307Box0_checked : strip307Box0.check 15 = true := by decide +kernel

def strip307Box1 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(-38377/50000), (40427/100000)⟩, (13733/100000), (90353/100000), (159/400), (58871/100000), (13733/100000), (6013/50000), (333406371569/300000000000), ⟨(2407817189/5000000000), (2456509493/5000000000)⟩, ⟨(-94273464812861/250000000000000), (99309309273511/500000000000000)⟩⟩,
   [⟨⟨(307/840), (41/112)⟩, [strip307Cell2, strip307Cell3, strip307Cell5, strip307Cell6, strip307Cell7]⟩,
    ⟨⟨(41/112), (11/30)⟩, [strip307Cell2, strip307Cell4, strip307Cell5, strip307Cell6, strip307Cell7]⟩]⟩

theorem strip307Box1_checked : strip307Box1.check 15 = true := by decide +kernel

def strip307Box2 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(20213/50000), (20603/20000)⟩, (1939/25000), (94463/100000), (34333/100000), (13143/25000), (1939/25000), (3441/50000), (333406371569/300000000000), ⟨(2407817189/5000000000), (38064829/78125000)⟩, ⟨(48669208841257/250000000000000), (784249671887/1562500000000)⟩⟩,
   [⟨⟨(307/840), (8590750328113/23437500000000)⟩, [strip307Cell8]⟩,
    ⟨⟨(8590750328113/23437500000000), (11/30)⟩, [strip307Cell8, strip307Cell9]⟩]⟩

theorem strip307Box2_checked : strip307Box2.check 15 = true := by decide +kernel

def strip307Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip307Box0, strip307Box0_checked⟩,
   ⟨strip307Box1, strip307Box1_checked⟩,
   ⟨strip307Box2, strip307Box2_checked⟩]

end Sharp.Step15.CountPlacement
