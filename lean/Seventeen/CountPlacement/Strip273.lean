module

public import Seventeen.Cover.Strip273

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip273Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 0 (by decide +kernel)⟩

def strip273Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/4)⟩, strip273From0.certified 1 (by decide +kernel)⟩

def strip273Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/40), (1093/3360)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 2 (by decide +kernel)⟩

def strip273Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 3 (by decide +kernel)⟩

def strip273Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(547/1680), (73/224)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 4 (by decide +kernel)⟩

def strip273Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(73/224), (137/420)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 5 (by decide +kernel)⟩

def strip273Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(13/40), (137/420)⟩, ⟨(-13/16), (-3/4)⟩, strip273From0.certified 6 (by decide +kernel)⟩

def strip273Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(13/40), (137/420)⟩, ⟨(-3/4), (-1/2)⟩, strip273From0.certified 7 (by decide +kernel)⟩

def strip273Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 8 (by decide +kernel)⟩

def strip273Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 9 (by decide +kernel)⟩

def strip273Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(13/40), (137/420)⟩, ⟨0, (1/2)⟩, strip273From0.certified 10 (by decide +kernel)⟩

def strip273Box0 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-7669/5000), (-18743/25000)⟩, (12309/100000), (18579/20000), (38409/100000), (7653/12500), (12309/100000), (4671/50000), (836771862819/700000000000), ⟨(2341874249/5000000000), (297798457/625000000)⟩, ⟨(-2283816366733/3125000000000), (-43893749049007/125000000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell0, strip273Cell1]⟩]⟩

theorem strip273Box0_checked : strip273Box0.check 17 = true := by decide +kernel

def strip273Box1 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-74973/100000), (17953/50000)⟩, (1533/10000), (11397/12500), (1009/2500), (31583/50000), (1533/10000), (5757/50000), (836771862819/700000000000), ⟨(2341874249/5000000000), (4783386839/10000000000)⟩, ⟨(-358624861480347/1000000000000000), (85876143920567/500000000000000)⟩⟩,
   [⟨⟨(13/40), (1093/3360)⟩, [strip273Cell2, strip273Cell6, strip273Cell7, strip273Cell8]⟩,
    ⟨⟨(1093/3360), (547/1680)⟩, [strip273Cell3, strip273Cell6, strip273Cell7, strip273Cell8]⟩,
    ⟨⟨(547/1680), (73/224)⟩, [strip273Cell4, strip273Cell6, strip273Cell7, strip273Cell8]⟩,
    ⟨⟨(73/224), (137/420)⟩, [strip273Cell5, strip273Cell6, strip273Cell7, strip273Cell8]⟩]⟩

theorem strip273Box1_checked : strip273Box1.check 17 = true := by decide +kernel

def strip273Box2 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(7181/20000), (151101/100000)⟩, (16641/100000), (90749/100000), (46249/100000), (34573/50000), (16641/100000), (3129/25000), (37825610782508628666482403012689561084019147458297/31671795818013243864173901143126846049350000000000), ⟨(2341874249/5000000000), (2395720523/5000000000)⟩, ⟨(16816998982069/100000000000000), (361995766745823/500000000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell9, strip273Cell10]⟩]⟩

theorem strip273Box2_checked : strip273Box2.check 17 = true := by decide +kernel

def strip273Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip273Box0, strip273Box0_checked⟩,
   ⟨strip273Box1, strip273Box1_checked⟩,
   ⟨strip273Box2, strip273Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
