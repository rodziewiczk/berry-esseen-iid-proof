module

public import Step16.Cover.Strip256

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip256Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(32/105), (257/840)⟩, ⟨0, (1/8)⟩, strip256From0.certified 0 (by decide +kernel)⟩

def strip256Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(32/105), (171/560)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 1 (by decide +kernel)⟩

def strip256Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(171/560), (257/840)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 2 (by decide +kernel)⟩

def strip256Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From0.certified 3 (by decide +kernel)⟩

def strip256Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From0.certified 4 (by decide +kernel)⟩

def strip256Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 5 (by decide +kernel)⟩

def strip256Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), (-3/8)⟩, strip256From0.certified 6 (by decide +kernel)⟩

def strip256Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/8), (-1/4)⟩, strip256From0.certified 7 (by decide +kernel)⟩

def strip256Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/4), 0⟩, strip256From0.certified 8 (by decide +kernel)⟩

def strip256Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/8)⟩, strip256From0.certified 9 (by decide +kernel)⟩

def strip256Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/4)⟩, strip256From0.certified 10 (by decide +kernel)⟩

def strip256Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(32/105), (257/840)⟩, ⟨(1/4), (1/2)⟩, strip256From0.certified 11 (by decide +kernel)⟩

def strip256Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 12 (by decide +kernel)⟩

def strip256Box0 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (4561/25000), (89337/100000), (46561/100000), (35803/50000), (4561/25000), (394/3125), (1856174538277083844995523529557699537155616332836743041189/1495710285846001358043543767781438641941042916837500000000), ⟨(1150766283/2500000000), (473020107/1000000000)⟩, ⟨(-39041660571459/50000000000000), (-88943876779353/250000000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell0, strip256Cell1, strip256Cell3, strip256Cell4, strip256Cell5]⟩,
    ⟨⟨(171/560), (257/840)⟩, [strip256Cell0, strip256Cell2, strip256Cell3, strip256Cell4, strip256Cell5]⟩]⟩

theorem strip256Box0_checked : strip256Box0.check 16 = true := by decide +kernel

def strip256Box1 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-19323/25000), (36093/100000)⟩, (10711/50000), (8733/10000), (9781/20000), (36703/50000), (10711/50000), (15001/100000), (4766508110852560177553035004971511060782072808871728262998911/3845705480166409791795005504957355125094499370972100000000000), ⟨(1150766283/2500000000), (593893761/1250000000)⟩, ⟨(-11475809143803/31250000000000), (21435407515773/125000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell6, strip256Cell7, strip256Cell8, strip256Cell9]⟩]⟩

theorem strip256Box1_checked : strip256Box1.check 16 = true := by decide +kernel

def strip256Box2 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(9023/25000), (16883/12500)⟩, (14427/100000), (45787/50000), (1701/4000), (8407/12500), (14427/100000), (9981/100000), (6256363676758446364646775379957464990453463744678579/5028892284316064506368858894404878562503650000000000), ⟨(1150766283/2500000000), (4704916541/10000000000)⟩, ⟨(10383364171509/62500000000000), (79433105961703/125000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell10, strip256Cell11, strip256Cell12]⟩]⟩

theorem strip256Box2_checked : strip256Box2.check 16 = true := by decide +kernel

def strip256Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip256Box0, strip256Box0_checked⟩,
   ⟨strip256Box1, strip256Box1_checked⟩,
   ⟨strip256Box2, strip256Box2_checked⟩]

end Sharp.Step16.CountPlacement
