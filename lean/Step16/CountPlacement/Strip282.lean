module

public import Step16.Cover.Strip282

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip282Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 0 (by decide +kernel)⟩

def strip282Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(47/140), (283/840)⟩, ⟨0, (1/4)⟩, strip282From0.certified 1 (by decide +kernel)⟩

def strip282Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(47/140), (283/840)⟩, ⟨0, (1/8)⟩, strip282From0.certified 2 (by decide +kernel)⟩

def strip282Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(47/140), (283/840)⟩, ⟨(1/8), (3/16)⟩, strip282From0.certified 3 (by decide +kernel)⟩

def strip282Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(47/140), (283/840)⟩, ⟨(3/16), (1/4)⟩, strip282From0.certified 4 (by decide +kernel)⟩

def strip282Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(47/140), (283/840)⟩, ⟨(1/4), (1/2)⟩, strip282From0.certified 5 (by decide +kernel)⟩

def strip282Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 6 (by decide +kernel)⟩

def strip282Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(47/140), (283/840)⟩, ⟨0, (1/8)⟩, strip282From0.certified 7 (by decide +kernel)⟩

def strip282Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(47/140), (113/336)⟩, ⟨(1/8), (5/32)⟩, strip282From0.certified 8 (by decide +kernel)⟩

def strip282Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(47/140), (1129/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip282From0.certified 9 (by decide +kernel)⟩

def strip282Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(1129/3360), (113/336)⟩, ⟨(-27/32), (-13/16)⟩, strip282From0.certified 10 (by decide +kernel)⟩

def strip282Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(113/336), (283/840)⟩, ⟨(1/8), (5/32)⟩, strip282From0.certified 11 (by decide +kernel)⟩

def strip282Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(113/336), (377/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip282From0.certified 12 (by decide +kernel)⟩

def strip282Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(377/1120), (283/840)⟩, ⟨(-27/32), (-13/16)⟩, strip282From0.certified 13 (by decide +kernel)⟩

def strip282Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(47/140), (283/840)⟩, ⟨(-13/16), (-3/4)⟩, strip282From0.certified 14 (by decide +kernel)⟩

def strip282Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(47/140), (283/840)⟩, ⟨(-3/4), (-1/2)⟩, strip282From0.certified 15 (by decide +kernel)⟩

def strip282Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From16.certified 0 (by decide +kernel)⟩

def strip282Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From16.certified 1 (by decide +kernel)⟩

def strip282Box0 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (12873/100000), (91983/100000), (39449/100000), (7663/12500), (12873/100000), (2027/20000), (98315052893/84000000000), ⟨(4722395621/10000000000), (4810879009/10000000000)⟩, ⟨(-367103744539763/500000000000000), (-44876925586363/125000000000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell0, strip282Cell1]⟩]⟩

theorem strip282Box0_checked : strip282Box0.check 16 = true := by decide +kernel

def strip282Box1 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-3041/4000), (36937/100000)⟩, (903/6250), (45477/50000), (20177/50000), (1954/3125), (903/6250), (5821/50000), (98315052893/84000000000), ⟨(4722395621/10000000000), (602637359/1250000000)⟩, ⟨(-1832620208719/5000000000000), (22259616129383/125000000000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell2, strip282Cell3, strip282Cell4, strip282Cell5, strip282Cell6]⟩]⟩

theorem strip282Box1_checked : strip282Box1.check 16 = true := by decide +kernel

def strip282Box2 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-3041/4000), (36937/100000)⟩, (15531/100000), (3613/4000), (41161/100000), (12643/20000), (15531/100000), (12147/100000), (98315052893/84000000000), ⟨(4722395621/10000000000), (4828113693/10000000000)⟩, ⟨(-14682293740413/40000000000000), (178336035478341/1000000000000000)⟩⟩,
   [⟨⟨(47/140), (1129/3360)⟩, [strip282Cell7, strip282Cell8, strip282Cell9, strip282Cell14, strip282Cell15, strip282Cell16]⟩,
    ⟨⟨(1129/3360), (113/336)⟩, [strip282Cell7, strip282Cell8, strip282Cell10, strip282Cell14, strip282Cell15, strip282Cell16]⟩,
    ⟨⟨(113/336), (377/1120)⟩, [strip282Cell7, strip282Cell11, strip282Cell12, strip282Cell14, strip282Cell15, strip282Cell16]⟩,
    ⟨⟨(377/1120), (283/840)⟩, [strip282Cell7, strip282Cell11, strip282Cell13, strip282Cell14, strip282Cell15, strip282Cell16]⟩]⟩

theorem strip282Box2_checked : strip282Box2.check 16 = true := by decide +kernel

def strip282Box3 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(4617/12500), (1419/1250)⟩, (2469/25000), (9377/10000), (36201/100000), (1453/2500), (2469/25000), (983/12500), (98315052893/84000000000), ⟨(4722395621/10000000000), (598921483/1250000000)⟩, ⟨(21803300582157/125000000000000), (849869584377/1562500000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell17]⟩]⟩

theorem strip282Box3_checked : strip282Box3.check 16 = true := by decide +kernel

def strip282Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip282Box0, strip282Box0_checked⟩,
   ⟨strip282Box1, strip282Box1_checked⟩,
   ⟨strip282Box2, strip282Box2_checked⟩,
   ⟨strip282Box3, strip282Box3_checked⟩]

end Sharp.Step16.CountPlacement
