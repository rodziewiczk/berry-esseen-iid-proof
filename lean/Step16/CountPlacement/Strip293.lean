module

public import Step16.Cover.Strip293

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip293Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 0 (by decide +kernel)⟩

def strip293Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(293/840), (7/20)⟩, ⟨0, (1/2)⟩, strip293From0.certified 1 (by decide +kernel)⟩

def strip293Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(293/840), (67/192)⟩, ⟨(-51/64), (-25/32)⟩, strip293From0.certified 2 (by decide +kernel)⟩

def strip293Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(67/192), (391/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip293From0.certified 3 (by decide +kernel)⟩

def strip293Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(391/1120), (2347/6720)⟩, ⟨(-51/64), (-25/32)⟩, strip293From0.certified 4 (by decide +kernel)⟩

def strip293Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(2347/6720), (587/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip293From0.certified 5 (by decide +kernel)⟩

def strip293Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(293/840), (587/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip293From0.certified 6 (by decide +kernel)⟩

def strip293Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(587/1680), (223637279096433/640000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip293From0.certified 7 (by decide +kernel)⟩

def strip293Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(587/1680), (7/20)⟩, ⟨(-25/32), (-3/4)⟩, strip293From0.certified 8 (by decide +kernel)⟩

def strip293Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(293/840), (7/20)⟩, ⟨(-3/4), (-5/8)⟩, strip293From0.certified 9 (by decide +kernel)⟩

def strip293Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(293/840), (7/20)⟩, ⟨(-5/8), (-1/2)⟩, strip293From0.certified 10 (by decide +kernel)⟩

def strip293Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/2), (-1/4)⟩, strip293From0.certified 11 (by decide +kernel)⟩

def strip293Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/4), 0⟩, strip293From0.certified 12 (by decide +kernel)⟩

def strip293Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 13 (by decide +kernel)⟩

def strip293Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(293/840), (7/20)⟩, ⟨0, (1/2)⟩, strip293From0.certified 14 (by decide +kernel)⟩

def strip293Box0 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-74367/50000), (-9503/12500)⟩, (2271/20000), (46361/50000), (18789/50000), (11561/20000), (2271/20000), (2353/25000), (142828809/125000000), ⟨(4765935793/10000000000), (1210880039/2500000000)⟩, ⟨(-90049515860313/125000000000000), (-45290687840879/125000000000000)⟩⟩,
   [⟨⟨(293/840), (7/20)⟩, [strip293Cell0, strip293Cell1]⟩]⟩

theorem strip293Box0_checked : strip293Box0.check 16 = true := by decide +kernel

def strip293Box1 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-3041/4000), (36937/100000)⟩, (9729/50000), (8761/10000), (11243/25000), (33107/50000), (9729/50000), (7963/50000), (142828809/125000000), ⟨(4765935793/10000000000), (4895520913/10000000000)⟩, ⟨(-14887279096433/40000000000000), (180825855963481/1000000000000000)⟩⟩,
   [⟨⟨(293/840), (67/192)⟩, [strip293Cell2, strip293Cell6, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩,
    ⟨⟨(67/192), (391/1120)⟩, [strip293Cell3, strip293Cell6, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩,
    ⟨⟨(391/1120), (2347/6720)⟩, [strip293Cell4, strip293Cell6, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩,
    ⟨⟨(2347/6720), (587/1680)⟩, [strip293Cell5, strip293Cell6, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩,
    ⟨⟨(587/1680), (223637279096433/640000000000000)⟩, [strip293Cell7, strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩,
    ⟨⟨(223637279096433/640000000000000), (7/20)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell11, strip293Cell12]⟩]⟩

theorem strip293Box1_checked : strip293Box1.check 16 = true := by decide +kernel

def strip293Box2 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(4617/12500), (26861/25000)⟩, (8721/100000), (9433/10000), (34733/100000), (27569/50000), (8721/100000), (7319/100000), (142828809/125000000), ⟨(4765935793/10000000000), (4826495883/10000000000)⟩, ⟨(22004325556281/125000000000000), (129644505913263/250000000000000)⟩⟩,
   [⟨⟨(293/840), (7/20)⟩, [strip293Cell13, strip293Cell14]⟩]⟩

theorem strip293Box2_checked : strip293Box2.check 16 = true := by decide +kernel

def strip293Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip293Box0, strip293Box0_checked⟩,
   ⟨strip293Box1, strip293Box1_checked⟩,
   ⟨strip293Box2, strip293Box2_checked⟩]

end Sharp.Step16.CountPlacement
