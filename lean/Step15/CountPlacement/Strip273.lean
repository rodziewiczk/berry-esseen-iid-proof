module

public import Step15.Cover.Strip273

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip273Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(13/40), (137/420)⟩, ⟨0, (1/8)⟩, strip273From0.certified 0 (by decide +kernel)⟩

def strip273Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(13/40), (547/1680)⟩, ⟨(1/8), (5/32)⟩, strip273From0.certified 1 (by decide +kernel)⟩

def strip273Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(13/40), (1093/3360)⟩, ⟨(5/32), (11/64)⟩, strip273From0.certified 2 (by decide +kernel)⟩

def strip273Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(13/40), (1093/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip273From0.certified 3 (by decide +kernel)⟩

def strip273Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(1093/3360), (547/1680)⟩, ⟨(5/32), (11/64)⟩, strip273From0.certified 4 (by decide +kernel)⟩

def strip273Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(-53/64), (-13/16)⟩, strip273From0.certified 5 (by decide +kernel)⟩

def strip273Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(547/1680), (137/420)⟩, ⟨(1/8), (5/32)⟩, strip273From0.certified 6 (by decide +kernel)⟩

def strip273Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(547/1680), (73/224)⟩, ⟨(5/32), (11/64)⟩, strip273From0.certified 7 (by decide +kernel)⟩

def strip273Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(547/1680), (73/224)⟩, ⟨(-53/64), (-13/16)⟩, strip273From0.certified 8 (by decide +kernel)⟩

def strip273Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(73/224), (137/420)⟩, ⟨(5/32), (11/64)⟩, strip273From0.certified 9 (by decide +kernel)⟩

def strip273Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(73/224), (137/420)⟩, ⟨(-53/64), (-13/16)⟩, strip273From0.certified 10 (by decide +kernel)⟩

def strip273Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(13/40), (547/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip273From0.certified 11 (by decide +kernel)⟩

def strip273Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(547/1680), (137/420)⟩, ⟨(-13/16), (-3/4)⟩, strip273From0.certified 12 (by decide +kernel)⟩

def strip273Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(13/40), (137/420)⟩, ⟨(-3/4), (-1/2)⟩, strip273From0.certified 13 (by decide +kernel)⟩

def strip273Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 14 (by decide +kernel)⟩

def strip273Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/2), (-3/8)⟩, strip273From0.certified 15 (by decide +kernel)⟩

def strip273Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(13/40), (137/420)⟩, ⟨(-3/8), (-5/16)⟩, strip273From16.certified 0 (by decide +kernel)⟩

def strip273Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(13/40), (137/420)⟩, ⟨(-5/16), (-1/4)⟩, strip273From16.certified 1 (by decide +kernel)⟩

def strip273Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/4), 0⟩, strip273From16.certified 2 (by decide +kernel)⟩

def strip273Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/8)⟩, strip273From16.certified 3 (by decide +kernel)⟩

def strip273Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/4)⟩, strip273From16.certified 4 (by decide +kernel)⟩

def strip273Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(13/40), (137/420)⟩, ⟨(1/4), (1/2)⟩, strip273From16.certified 5 (by decide +kernel)⟩

def strip273Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From16.certified 6 (by decide +kernel)⟩

def strip273Box0 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-40357/25000), (-77343/100000)⟩, (3779/20000), (87707/100000), (9423/20000), (17769/25000), (3779/20000), (14131/100000), (4121669160224254305838523511682925941071663746841249221071/3449609444847041365475286686237268319137272711768750000000), ⟨(2341874249/5000000000), (4820652613/10000000000)⟩, ⟨(-194547077502841/250000000000000), (-181127580040407/500000000000000)⟩⟩,
   [⟨⟨(13/40), (1093/3360)⟩, [strip273Cell0, strip273Cell1, strip273Cell2, strip273Cell3, strip273Cell11, strip273Cell13, strip273Cell14]⟩,
    ⟨⟨(1093/3360), (547/1680)⟩, [strip273Cell0, strip273Cell1, strip273Cell4, strip273Cell5, strip273Cell11, strip273Cell13, strip273Cell14]⟩,
    ⟨⟨(547/1680), (73/224)⟩, [strip273Cell0, strip273Cell6, strip273Cell7, strip273Cell8, strip273Cell12, strip273Cell13, strip273Cell14]⟩,
    ⟨⟨(73/224), (137/420)⟩, [strip273Cell0, strip273Cell6, strip273Cell9, strip273Cell10, strip273Cell12, strip273Cell13, strip273Cell14]⟩]⟩

theorem strip273Box0_checked : strip273Box0.check 15 = true := by decide +kernel

def strip273Box1 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-2417/3125), (40033/100000)⟩, (10759/50000), (5377/6250), (12223/25000), (72579/100000), (10759/50000), (129/800), (1416338141730524137452180545429270324621156486564018311941378705541/1185776998329480575532167539368041897981862474430171082650000000000), ⟨(2341874249/5000000000), (4838755861/10000000000)⟩, ⟨(-11695272916037/31250000000000), (193709913383413/1000000000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell15, strip273Cell16, strip273Cell17, strip273Cell18, strip273Cell19]⟩]⟩

theorem strip273Box1_checked : strip273Box1.check 15 = true := by decide +kernel

def strip273Box2 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(1251/3125), (131627/100000)⟩, (13967/100000), (45481/50000), (10519/25000), (6531/10000), (13967/100000), (2623/25000), (836771862819/700000000000), ⟨(2341874249/5000000000), (149576741/312500000)⟩, ⟨(2929684685499/15625000000000), (19688337687607/31250000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell20, strip273Cell21, strip273Cell22]⟩]⟩

theorem strip273Box2_checked : strip273Box2.check 15 = true := by decide +kernel

def strip273Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip273Box0, strip273Box0_checked⟩,
   ⟨strip273Box1, strip273Box1_checked⟩,
   ⟨strip273Box2, strip273Box2_checked⟩]

end Sharp.Step15.CountPlacement
