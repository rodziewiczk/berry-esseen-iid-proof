module

public import Seventeen.Cover.Strip224

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip224Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 0 (by decide +kernel)⟩

def strip224Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(4/15), (15/56)⟩, ⟨0, (1/8)⟩, strip224From0.certified 1 (by decide +kernel)⟩

def strip224Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(4/15), (15/56)⟩, ⟨(1/8), (3/16)⟩, strip224From0.certified 2 (by decide +kernel)⟩

def strip224Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(4533565474947459/17000000000000000), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 3 (by decide +kernel)⟩

def strip224Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(4/15), (2271951276578819/8500000000000000)⟩, ⟨(1/8), (3/16)⟩, strip224From0.certified 4 (by decide +kernel)⟩

def strip224Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(4/15), (449/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 5 (by decide +kernel)⟩

def strip224Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(449/1680), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 6 (by decide +kernel)⟩

def strip224Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 7 (by decide +kernel)⟩

def strip224Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 8 (by decide +kernel)⟩

def strip224Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(4/15), (567931494289373/2125000000000000)⟩, ⟨(1/8), (3/16)⟩, strip224From0.certified 9 (by decide +kernel)⟩

def strip224Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(4/15), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 10 (by decide +kernel)⟩

def strip224Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 11 (by decide +kernel)⟩

def strip224Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 12 (by decide +kernel)⟩

def strip224Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 13 (by decide +kernel)⟩

def strip224Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(4/15), (15/56)⟩, ⟨0, (1/2)⟩, strip224From0.certified 14 (by decide +kernel)⟩

def strip224Box0 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-42633/25000), (-78257/100000)⟩, (4713/25000), (22603/25000), (49849/100000), (19181/25000), (4713/25000), (5483/50000), (31531846797599223367132004088602124458145454396504135303/23431786923804360235556247789736653826032164469600000000), ⟨(4422166387/10000000000), (4551912847/10000000000)⟩, ⟨(-194061700406151/250000000000000), (-346065474947459/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (4533565474947459/17000000000000000)⟩, [strip224Cell0, strip224Cell1, strip224Cell2]⟩,
    ⟨⟨(4533565474947459/17000000000000000), (15/56)⟩, [strip224Cell0, strip224Cell1, strip224Cell2, strip224Cell3]⟩]⟩

theorem strip224Box0_checked : strip224Box0.check 17 = true := by decide +kernel

def strip224Box1 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-39129/50000), (33717/100000)⟩, (9603/50000), (22511/25000), (24929/50000), (9433/12500), (9603/50000), (11747/100000), (369117510538031581252791240924665704074773253646954163317/273322072983180383454210926011538083117611479175400000000), ⟨(4422166387/10000000000), (4554199611/10000000000)⟩, ⟨(-178201276578819/500000000000000), (153553948284087/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (449/1680)⟩, [strip224Cell4, strip224Cell5, strip224Cell7, strip224Cell8]⟩,
    ⟨⟨(449/1680), (2271951276578819/8500000000000000)⟩, [strip224Cell4, strip224Cell6, strip224Cell7, strip224Cell8]⟩,
    ⟨⟨(2271951276578819/8500000000000000), (15/56)⟩, [strip224Cell6, strip224Cell7, strip224Cell8]⟩]⟩

theorem strip224Box1_checked : strip224Box1.check 17 = true := by decide +kernel

def strip224Box2 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-39129/50000), (33717/100000)⟩, (3663/20000), (45291/50000), (46699/100000), (35963/50000), (3663/20000), (1347/12500), (625131077110040035609542863946098985886035391508430922541843/463569155600844648013645812351226933658316967669201600000000), ⟨(4422166387/10000000000), (1137110437/2500000000)⟩, ⟨(-44493994289373/125000000000000), (38339952604329/250000000000000)⟩⟩,
   [⟨⟨(4/15), (567931494289373/2125000000000000)⟩, [strip224Cell9, strip224Cell10, strip224Cell11, strip224Cell12]⟩,
    ⟨⟨(567931494289373/2125000000000000), (15/56)⟩, [strip224Cell10, strip224Cell11, strip224Cell12]⟩]⟩

theorem strip224Box2_checked : strip224Box2.check 17 = true := by decide +kernel

def strip224Box3 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(8429/25000), (145691/100000)⟩, (18841/100000), (90417/100000), (49631/100000), (609/800), (18841/100000), (10943/100000), (4154764091743040572103625680303886519265971975802326821271/3087701941880672432982416785498912091423888920683200000000), ⟨(4422166387/10000000000), (4551841771/10000000000)⟩, ⟨(37274440476023/250000000000000), (663162379458761/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell13, strip224Cell14]⟩]⟩

theorem strip224Box3_checked : strip224Box3.check 17 = true := by decide +kernel

def strip224Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip224Box0, strip224Box0_checked⟩,
   ⟨strip224Box1, strip224Box1_checked⟩,
   ⟨strip224Box2, strip224Box2_checked⟩,
   ⟨strip224Box3, strip224Box3_checked⟩]

end Sharp.Seventeen.CountPlacement
