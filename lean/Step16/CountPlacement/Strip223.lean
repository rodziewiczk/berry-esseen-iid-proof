module

public import Step16.Cover.Strip223

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From0.certified 0 (by decide +kernel)⟩

def strip223Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/2), 0⟩, strip223From0.certified 1 (by decide +kernel)⟩

def strip223Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From0.certified 2 (by decide +kernel)⟩

def strip223Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/2), (-3/8)⟩, strip223From0.certified 3 (by decide +kernel)⟩

def strip223Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/8), (-1/4)⟩, strip223From0.certified 4 (by decide +kernel)⟩

def strip223Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/4), 0⟩, strip223From0.certified 5 (by decide +kernel)⟩

def strip223Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/4), 0⟩, strip223From0.certified 6 (by decide +kernel)⟩

def strip223Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(223/840), (4/15)⟩, ⟨0, (1/8)⟩, strip223From0.certified 7 (by decide +kernel)⟩

def strip223Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(223/840), (149/560)⟩, ⟨(1/8), (3/16)⟩, strip223From0.certified 8 (by decide +kernel)⟩

def strip223Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(149/560), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From0.certified 9 (by decide +kernel)⟩

def strip223Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(223/840), (149/560)⟩, ⟨(-13/16), (-3/4)⟩, strip223From0.certified 10 (by decide +kernel)⟩

def strip223Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(149/560), (4/15)⟩, ⟨(-13/16), (-3/4)⟩, strip223From0.certified 11 (by decide +kernel)⟩

def strip223Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From0.certified 12 (by decide +kernel)⟩

def strip223Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(223/840), (4/15)⟩, ⟨(-5/8), (-1/2)⟩, strip223From0.certified 13 (by decide +kernel)⟩

def strip223Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/2), (-1/4)⟩, strip223From0.certified 14 (by decide +kernel)⟩

def strip223Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/4), 0⟩, strip223From0.certified 15 (by decide +kernel)⟩

def strip223Box0 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-21699/12500), (-40411/50000)⟩, (961/5000), (17887/20000), (1051/2000), (40209/50000), (961/5000), (5887/50000), (4045347802448015890740324275332733394880880116703255754424667/2992394499776246988775873473597662622764172491374455750000000), ⟨(2207932193/5000000000), (569495467/1250000000)⟩, ⟨(-12357482138433/15625000000000), (-89224747851323/250000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell0, strip223Cell1]⟩]⟩

theorem strip223Box0_checked : strip223Box0.check 16 = true := by decide +kernel

def strip223Box1 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-87519/50000), (-40411/50000)⟩, (717/3125), (43687/50000), (7019/12500), (41943/50000), (717/3125), (13541/100000), (993820191582602174534076922688091581250707225947/741824901939785208672944541238344264334500000000), ⟨(2207932193/5000000000), (4581435971/10000000000)⟩, ⟨(-400962694745949/500000000000000), (-89224747851323/250000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell2, strip223Cell3, strip223Cell4, strip223Cell5]⟩]⟩

theorem strip223Box1_checked : strip223Box1.check 16 = true := by decide +kernel

def strip223Box2 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-80823/100000), (33739/100000)⟩, (10639/50000), (22081/25000), (51137/100000), (19111/25000), (10639/50000), (12477/100000), (479631015766104384647579933409909756692629770608752251421513/356831099388235491348183618555727244905857782012249250000000), ⟨(2207932193/5000000000), (71407157/156250000)⟩, ⟨(-5771340650211/15625000000000), (2409206070023/15625000000000)⟩⟩,
   [⟨⟨(223/840), (149/560)⟩, [strip223Cell6, strip223Cell7, strip223Cell8, strip223Cell10, strip223Cell12]⟩,
    ⟨⟨(149/560), (4/15)⟩, [strip223Cell6, strip223Cell7, strip223Cell9, strip223Cell11, strip223Cell12]⟩]⟩

theorem strip223Box2_checked : strip223Box2.check 16 = true := by decide +kernel

def strip223Box3 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(16869/50000), (148299/100000)⟩, (26913/100000), (8483/10000), (29541/50000), (3449/4000), (26913/100000), (16219/100000), (69657301733964499531189254347175859039803475373/52246823246573502236571719328362786016750000000), ⟨(2207932193/5000000000), (4608429023/10000000000)⟩, ⟨(37245608163717/250000000000000), (683425415681877/1000000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell13, strip223Cell14, strip223Cell15]⟩]⟩

theorem strip223Box3_checked : strip223Box3.check 16 = true := by decide +kernel

def strip223Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip223Box0, strip223Box0_checked⟩,
   ⟨strip223Box1, strip223Box1_checked⟩,
   ⟨strip223Box2, strip223Box2_checked⟩,
   ⟨strip223Box3, strip223Box3_checked⟩]

end Sharp.Step16.CountPlacement
