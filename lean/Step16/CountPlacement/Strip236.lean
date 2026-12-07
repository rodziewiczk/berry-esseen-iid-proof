module

public import Step16.Cover.Strip236

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip236Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-1/4)⟩, strip236From0.certified 0 (by decide +kernel)⟩

def strip236Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From0.certified 1 (by decide +kernel)⟩

def strip236Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/8)⟩, strip236From0.certified 2 (by decide +kernel)⟩

def strip236Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(59/210), (9/32)⟩, ⟨(1/8), (5/32)⟩, strip236From0.certified 3 (by decide +kernel)⟩

def strip236Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(9/32), (473/1680)⟩, ⟨(1/8), (5/32)⟩, strip236From0.certified 4 (by decide +kernel)⟩

def strip236Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(473/1680), (947/3360)⟩, ⟨(1/8), (5/32)⟩, strip236From0.certified 5 (by decide +kernel)⟩

def strip236Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(947/3360), (79/280)⟩, ⟨(1/8), (5/32)⟩, strip236From0.certified 6 (by decide +kernel)⟩

def strip236Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/4)⟩, strip236From0.certified 7 (by decide +kernel)⟩

def strip236Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(59/210), (79/280)⟩, ⟨(1/4), (1/2)⟩, strip236From0.certified 8 (by decide +kernel)⟩

def strip236Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From0.certified 9 (by decide +kernel)⟩

def strip236Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(59/210), (1124266268643103/4000000000000000)⟩, ⟨0, (1/8)⟩, strip236From0.certified 10 (by decide +kernel)⟩

def strip236Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(59/210), (473/1680)⟩, ⟨(1/8), (3/16)⟩, strip236From0.certified 11 (by decide +kernel)⟩

def strip236Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(473/1680), (79/280)⟩, ⟨(1/8), (3/16)⟩, strip236From0.certified 12 (by decide +kernel)⟩

def strip236Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(59/210), (473/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip236From0.certified 13 (by decide +kernel)⟩

def strip236Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(473/1680), (79/280)⟩, ⟨(-13/16), (-3/4)⟩, strip236From0.certified 14 (by decide +kernel)⟩

def strip236Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From0.certified 15 (by decide +kernel)⟩

def strip236Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From16.certified 0 (by decide +kernel)⟩

def strip236Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(59/210), (449692364619631/1600000000000000)⟩, ⟨0, (1/8)⟩, strip236From16.certified 1 (by decide +kernel)⟩

def strip236Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(59/210), (79/280)⟩, ⟨(1/8), (3/16)⟩, strip236From16.certified 2 (by decide +kernel)⟩

def strip236Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(59/210), (473/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip236From16.certified 3 (by decide +kernel)⟩

def strip236Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(473/1680), (79/280)⟩, ⟨(-13/16), (-3/4)⟩, strip236From16.certified 4 (by decide +kernel)⟩

def strip236Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From16.certified 5 (by decide +kernel)⟩

def strip236Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From16.certified 6 (by decide +kernel)⟩

def strip236Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-1/4)⟩, strip236From16.certified 7 (by decide +kernel)⟩

def strip236Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From16.certified 8 (by decide +kernel)⟩

def strip236Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(59/210), (79/280)⟩, ⟨0, (1/2)⟩, strip236From16.certified 9 (by decide +kernel)⟩

def strip236Box0 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-42409/25000), (-80313/100000)⟩, (5359/25000), (87941/100000), (52147/100000), (15827/20000), (5359/25000), (13469/100000), (2880059877385536088536390643029369707599152515989603289759/2218753466493022978263473906540541322629294113860742187500), ⟨(4494642817/10000000000), (4646888909/10000000000)⟩, ⟨(-197069911741781/250000000000000), (-360978248561721/1000000000000000)⟩⟩,
   [⟨⟨(59/210), (9/32)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell3]⟩,
    ⟨⟨(9/32), (473/1680)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell4]⟩,
    ⟨⟨(473/1680), (947/3360)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell5]⟩,
    ⟨⟨(947/3360), (79/280)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell6]⟩]⟩

theorem strip236Box0_checked : strip236Box0.check 16 = true := by decide +kernel

def strip236Box1 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-40157/50000), (17039/50000)⟩, (1489/10000), (91577/100000), (42739/100000), (67553/100000), (1489/10000), (9469/100000), (352615808926658955805814558443309218734585875151344118538/269194974721027835436919511131694337125700937517041015625), ⟨(4494642817/10000000000), (287666063/625000000)⟩, ⟨(-11551806091891/31250000000000), (4901542047457/31250000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell7, strip236Cell8, strip236Cell9]⟩]⟩

theorem strip236Box1_checked : strip236Box1.check 16 = true := by decide +kernel

def strip236Box2 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-40157/50000), (17039/50000)⟩, (19319/100000), (89083/100000), (9863/20000), (7401/10000), (19319/100000), (6211/50000), (32895929709161862056691978757183508099304994248479742891/25205921232091489556483321924240828623311642288085937500), ⟨(4494642817/10000000000), (2316315179/5000000000)⟩, ⟨(-93016268643103/250000000000000), (39467694334981/250000000000000)⟩⟩,
   [⟨⟨(59/210), (1124266268643103/4000000000000000)⟩, [strip236Cell10, strip236Cell11, strip236Cell13, strip236Cell15, strip236Cell16]⟩,
    ⟨⟨(1124266268643103/4000000000000000), (473/1680)⟩, [strip236Cell11, strip236Cell13, strip236Cell15, strip236Cell16]⟩,
    ⟨⟨(473/1680), (79/280)⟩, [strip236Cell12, strip236Cell14, strip236Cell15, strip236Cell16]⟩]⟩

theorem strip236Box2_checked : strip236Box2.check 16 = true := by decide +kernel

def strip236Box3 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-40157/50000), (17039/50000)⟩, (9529/50000), (44691/50000), (40727/100000), (9029/12500), (9529/50000), (1489/12500), (42083/32000), ⟨(4494642817/10000000000), (926173883/2000000000)⟩, ⟨(-37192364619631/100000000000000), (15781076792437/100000000000000)⟩⟩,
   [⟨⟨(59/210), (449692364619631/1600000000000000)⟩, [strip236Cell17, strip236Cell18, strip236Cell19, strip236Cell21, strip236Cell22]⟩,
    ⟨⟨(449692364619631/1600000000000000), (473/1680)⟩, [strip236Cell18, strip236Cell19, strip236Cell21, strip236Cell22]⟩,
    ⟨⟨(473/1680), (79/280)⟩, [strip236Cell18, strip236Cell20, strip236Cell21, strip236Cell22]⟩]⟩

theorem strip236Box3_checked : strip236Box3.check 16 = true := by decide +kernel

def strip236Box4 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(34077/100000), (37117/25000)⟩, (5027/20000), (42779/50000), (11219/20000), (82861/100000), (5027/20000), (8077/50000), (4008502457877501852009563167114975304429385873/3098312443774426494672006151671739126718750000), ⟨(4494642817/10000000000), (1167924549/2500000000)⟩, ⟨(153163943274909/1000000000000000), (43349855485233/62500000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell23, strip236Cell24, strip236Cell25]⟩]⟩

theorem strip236Box4_checked : strip236Box4.check 16 = true := by decide +kernel

def strip236Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip236Box0, strip236Box0_checked⟩,
   ⟨strip236Box1, strip236Box1_checked⟩,
   ⟨strip236Box2, strip236Box2_checked⟩,
   ⟨strip236Box3, strip236Box3_checked⟩,
   ⟨strip236Box4, strip236Box4_checked⟩]

end Sharp.Step16.CountPlacement
