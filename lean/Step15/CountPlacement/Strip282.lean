module

public import Step15.Cover.Strip282

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip282Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(47/140), (283/840)⟩, ⟨(-3/4), (-1/2)⟩, strip282From0.certified 0 (by decide +kernel)⟩

def strip282Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 1 (by decide +kernel)⟩

def strip282Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(47/140), (283/840)⟩, ⟨(-1/2), (-1/4)⟩, strip282From0.certified 2 (by decide +kernel)⟩

def strip282Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(47/140), (283/840)⟩, ⟨(-1/4), 0⟩, strip282From0.certified 3 (by decide +kernel)⟩

def strip282Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(47/140), (113/336)⟩, ⟨0, (1/16)⟩, strip282From0.certified 4 (by decide +kernel)⟩

def strip282Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(113/336), (283/840)⟩, ⟨0, (1/16)⟩, strip282From0.certified 5 (by decide +kernel)⟩

def strip282Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(47/140), (113/336)⟩, ⟨(1/16), (1/8)⟩, strip282From0.certified 6 (by decide +kernel)⟩

def strip282Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(113/336), (283/840)⟩, ⟨(1/16), (1/8)⟩, strip282From0.certified 7 (by decide +kernel)⟩

def strip282Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(47/140), (113/336)⟩, ⟨(1/8), (3/16)⟩, strip282From0.certified 8 (by decide +kernel)⟩

def strip282Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(113/336), (377/1120)⟩, ⟨(1/8), (5/32)⟩, strip282From0.certified 9 (by decide +kernel)⟩

def strip282Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(377/1120), (283/840)⟩, ⟨(1/8), (5/32)⟩, strip282From0.certified 10 (by decide +kernel)⟩

def strip282Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(113/336), (377/1120)⟩, ⟨(5/32), (3/16)⟩, strip282From0.certified 11 (by decide +kernel)⟩

def strip282Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(377/1120), (283/840)⟩, ⟨(5/32), (3/16)⟩, strip282From0.certified 12 (by decide +kernel)⟩

def strip282Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(47/140), (283/840)⟩, ⟨(-13/16), (-3/4)⟩, strip282From0.certified 13 (by decide +kernel)⟩

def strip282Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(47/140), (283/840)⟩, ⟨0, (1/2)⟩, strip282From0.certified 14 (by decide +kernel)⟩

def strip282Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 15 (by decide +kernel)⟩

def strip282Box0 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (15999/100000), (89423/100000), (10911/25000), (66161/100000), (15999/100000), (6247/50000), (98315052893/84000000000), ⟨(4722395621/10000000000), (4838036207/10000000000)⟩, ⟨(-381667838334023/500000000000000), (-36489950963467/100000000000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell0, strip282Cell1]⟩]⟩

theorem strip282Box0_checked : strip282Box0.check 15 = true := by decide +kernel

def strip282Box1 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (4791/25000), (87333/100000), (45909/100000), (13699/20000), (4791/25000), (14901/100000), (98315052893/84000000000), ⟨(4722395621/10000000000), (1214948413/2500000000)⟩, ⟨(-93880278820923/250000000000000), (24348781144933/125000000000000)⟩⟩,
   [⟨⟨(47/140), (113/336)⟩, [strip282Cell2, strip282Cell3, strip282Cell4, strip282Cell6, strip282Cell8, strip282Cell13]⟩,
    ⟨⟨(113/336), (377/1120)⟩, [strip282Cell2, strip282Cell3, strip282Cell5, strip282Cell7, strip282Cell9, strip282Cell11, strip282Cell13]⟩,
    ⟨⟨(377/1120), (283/840)⟩, [strip282Cell2, strip282Cell3, strip282Cell5, strip282Cell7, strip282Cell10, strip282Cell12, strip282Cell13]⟩]⟩

theorem strip282Box1_checked : strip282Box1.check 15 = true := by decide +kernel

def strip282Box2 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(40081/100000), (60383/50000)⟩, (11451/100000), (18477/20000), (38839/100000), (30473/50000), (11451/100000), (4517/50000), (98315052893/84000000000), ⟨(4722395621/10000000000), (7510311/15625000)⟩, ⟨(189278338885301/1000000000000000), (453495109113/781250000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell14, strip282Cell15]⟩]⟩

theorem strip282Box2_checked : strip282Box2.check 15 = true := by decide +kernel

def strip282Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip282Box0, strip282Box0_checked⟩,
   ⟨strip282Box1, strip282Box1_checked⟩,
   ⟨strip282Box2, strip282Box2_checked⟩]

end Sharp.Step15.CountPlacement
