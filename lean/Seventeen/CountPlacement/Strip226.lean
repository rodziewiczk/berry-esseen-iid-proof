module

public import Seventeen.Cover.Strip226

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From0.certified 0 (by decide +kernel)⟩

def strip226Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From0.certified 1 (by decide +kernel)⟩

def strip226Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(113/420), (227/840)⟩, ⟨(1/8), (3/16)⟩, strip226From0.certified 2 (by decide +kernel)⟩

def strip226Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(113/420), (151/560)⟩, ⟨(-13/16), (-3/4)⟩, strip226From0.certified 3 (by decide +kernel)⟩

def strip226Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(151/560), (227/840)⟩, ⟨(-13/16), (-3/4)⟩, strip226From0.certified 4 (by decide +kernel)⟩

def strip226Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(113/420), (151/560)⟩, ⟨(-13/16), (-3/4)⟩, strip226From0.certified 5 (by decide +kernel)⟩

def strip226Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(151/560), (227/840)⟩, ⟨(-13/16), (-3/4)⟩, strip226From0.certified 6 (by decide +kernel)⟩

def strip226Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From0.certified 7 (by decide +kernel)⟩

def strip226Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From0.certified 8 (by decide +kernel)⟩

def strip226Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(113/420), (915125856169203/3400000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip226From0.certified 9 (by decide +kernel)⟩

def strip226Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From0.certified 10 (by decide +kernel)⟩

def strip226Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From0.certified 11 (by decide +kernel)⟩

def strip226Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-5/8)⟩, strip226From0.certified 12 (by decide +kernel)⟩

def strip226Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(113/420), (227/840)⟩, ⟨(-5/8), (-1/2)⟩, strip226From0.certified 13 (by decide +kernel)⟩

def strip226Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-1/4)⟩, strip226From0.certified 14 (by decide +kernel)⟩

def strip226Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From0.certified 15 (by decide +kernel)⟩

def strip226Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(113/420), (227/840)⟩, ⟨0, (1/2)⟩, strip226From16.certified 0 (by decide +kernel)⟩

def strip226Box0 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-42633/25000), (-38947/50000)⟩, (18759/100000), (90401/100000), (619/1250), (15267/20000), (18759/100000), (5543/50000), (2356107860698037169722249751355867533333761802137437009242877/1759751041239890176861099170232435072322581880020575000000000), ⟨(4434647649/10000000000), (4563377839/10000000000)⟩, ⟨(-194550487410087/250000000000000), (-172716221985603/500000000000000)⟩⟩,
   [⟨⟨(113/420), (151/560)⟩, [strip226Cell0, strip226Cell1, strip226Cell2, strip226Cell3]⟩,
    ⟨⟨(151/560), (227/840)⟩, [strip226Cell0, strip226Cell1, strip226Cell2, strip226Cell4]⟩]⟩

theorem strip226Box0_checked : strip226Box0.check 17 = true := by decide +kernel

def strip226Box1 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-15579/20000), (33959/100000)⟩, (596/3125), (3603/4000), (49391/100000), (14991/20000), (596/3125), (5887/50000), (68936377305198486250009020559575884742312626357997803572876133/51323737604586638567913247460916191536025398784983612500000000), ⟨(4434647649/10000000000), (4565394733/10000000000)⟩, ⟨(-71124284545407/200000000000000), (155036239737947/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (151/560)⟩, [strip226Cell5, strip226Cell7, strip226Cell8]⟩,
    ⟨⟨(151/560), (227/840)⟩, [strip226Cell6, strip226Cell7, strip226Cell8]⟩]⟩

theorem strip226Box1_checked : strip226Box1.check 17 = true := by decide +kernel

def strip226Box2 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-15579/20000), (33959/100000)⟩, (21583/100000), (2776/3125), (51461/100000), (1917/2500), (21583/100000), (6431/50000), (6680450660138780910798852037185276151537321486809351102629333/5003710374804475452949623118343626664487211942598925000000000), ⟨(4434647649/10000000000), (4581542857/10000000000)⟩, ⟨(-71375856169203/200000000000000), (155584613880863/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (915125856169203/3400000000000000)⟩, [strip226Cell9, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14]⟩,
    ⟨⟨(915125856169203/3400000000000000), (151/560)⟩, [strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14]⟩,
    ⟨⟨(151/560), (227/840)⟩, [strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell14]⟩]⟩

theorem strip226Box2_checked : strip226Box2.check 17 = true := by decide +kernel

def strip226Box3 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(16979/50000), (36453/25000)⟩, (17669/100000), (11373/12500), (48161/100000), (74623/100000), (17669/100000), (1037/10000), (819194483713532284088766753052648967689982065250730163033/611214673711448157466589477726693477100569218085156250000), ⟨(4434647649/10000000000), (284771699/625000000)⟩, ⟨(75295882432371/500000000000000), (10380782743647/15625000000000)⟩⟩,
   [⟨⟨(113/420), (227/840)⟩, [strip226Cell15, strip226Cell16]⟩]⟩

theorem strip226Box3_checked : strip226Box3.check 17 = true := by decide +kernel

def strip226Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip226Box0, strip226Box0_checked⟩,
   ⟨strip226Box1, strip226Box1_checked⟩,
   ⟨strip226Box2, strip226Box2_checked⟩,
   ⟨strip226Box3, strip226Box3_checked⟩]

end Sharp.Seventeen.CountPlacement
