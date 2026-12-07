module

public import Seventeen.Cover.Strip279

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip279Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 0 (by decide +kernel)⟩

def strip279Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/8)⟩, strip279From0.certified 1 (by decide +kernel)⟩

def strip279Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(93/280), (559/1680)⟩, ⟨(1/8), (5/32)⟩, strip279From0.certified 2 (by decide +kernel)⟩

def strip279Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(93/280), (1117/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip279From0.certified 3 (by decide +kernel)⟩

def strip279Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(1117/3360), (559/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip279From0.certified 4 (by decide +kernel)⟩

def strip279Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(559/1680), (1/3)⟩, ⟨(1/8), (5/32)⟩, strip279From0.certified 5 (by decide +kernel)⟩

def strip279Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(559/1680), (373/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip279From0.certified 6 (by decide +kernel)⟩

def strip279Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(373/1120), (1/3)⟩, ⟨(-27/32), (-13/16)⟩, strip279From0.certified 7 (by decide +kernel)⟩

def strip279Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(93/280), (1/3)⟩, ⟨(-13/16), (-3/4)⟩, strip279From0.certified 8 (by decide +kernel)⟩

def strip279Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(93/280), (1/3)⟩, ⟨(-3/4), (-1/2)⟩, strip279From0.certified 9 (by decide +kernel)⟩

def strip279Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(93/280), (1/3)⟩, ⟨(-3/4), (-1/2)⟩, strip279From0.certified 10 (by decide +kernel)⟩

def strip279Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 11 (by decide +kernel)⟩

def strip279Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 12 (by decide +kernel)⟩

def strip279Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(93/280), (1/3)⟩, ⟨0, (1/2)⟩, strip279From0.certified 13 (by decide +kernel)⟩

def strip279Box0 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-87023/50000), (-18711/25000)⟩, (15513/100000), (1821/2000), (20839/50000), (319/500), (15513/100000), (11971/100000), (11785113019/10000000000), ⟨(294363707/625000000), (1202464959/2500000000)⟩, ⟨(-104642108127057/125000000000000), (-5507839321677/15625000000000)⟩⟩,
   [⟨⟨(93/280), (1117/3360)⟩, [strip279Cell0, strip279Cell1, strip279Cell2, strip279Cell3, strip279Cell8, strip279Cell9]⟩,
    ⟨⟨(1117/3360), (559/1680)⟩, [strip279Cell0, strip279Cell1, strip279Cell2, strip279Cell4, strip279Cell8, strip279Cell9]⟩,
    ⟨⟨(559/1680), (373/1120)⟩, [strip279Cell0, strip279Cell1, strip279Cell5, strip279Cell6, strip279Cell8, strip279Cell9]⟩,
    ⟨⟨(373/1120), (1/3)⟩, [strip279Cell0, strip279Cell1, strip279Cell5, strip279Cell7, strip279Cell8, strip279Cell9]⟩]⟩

theorem strip279Box0_checked : strip279Box0.check 17 = true := by decide +kernel

def strip279Box1 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-14969/20000), (4499/12500)⟩, (1713/10000), (90043/100000), (41817/100000), (12803/20000), (1713/10000), (412/3125), (11785113019/10000000000), ⟨(294363707/625000000), (4819737471/10000000000)⟩, ⟨(-72146650203399/200000000000000), (21683998882029/125000000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell10, strip279Cell11]⟩]⟩

theorem strip279Box1_checked : strip279Box1.check 17 = true := by decide +kernel

def strip279Box2 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(35991/100000), (22953/20000)⟩, (4951/50000), (18847/20000), (9059/25000), (58377/100000), (4951/50000), (7753/100000), (11785113019/10000000000), ⟨(294363707/625000000), (477542593/1000000000)⟩, ⟨(10594444178637/62500000000000), (10961035137129/20000000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell12, strip279Cell13]⟩]⟩

theorem strip279Box2_checked : strip279Box2.check 17 = true := by decide +kernel

def strip279Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip279Box0, strip279Box0_checked⟩,
   ⟨strip279Box1, strip279Box1_checked⟩,
   ⟨strip279Box2, strip279Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
