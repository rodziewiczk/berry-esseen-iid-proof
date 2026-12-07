module

public import Eighteen.Cover.Strip254

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip254Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 0 (by decide +kernel)⟩

def strip254Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(127/420), (509/1680)⟩, ⟨0, (1/16)⟩, strip254From0.certified 1 (by decide +kernel)⟩

def strip254Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(509/1680), (17/56)⟩, ⟨0, (1/16)⟩, strip254From0.certified 2 (by decide +kernel)⟩

def strip254Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(127/420), (509/1680)⟩, ⟨(1/16), (1/8)⟩, strip254From0.certified 3 (by decide +kernel)⟩

def strip254Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(509/1680), (17/56)⟩, ⟨(1/16), (1/8)⟩, strip254From0.certified 4 (by decide +kernel)⟩

def strip254Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/8)⟩, strip254From0.certified 5 (by decide +kernel)⟩

def strip254Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 6 (by decide +kernel)⟩

def strip254Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 7 (by decide +kernel)⟩

def strip254Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(127/420), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From0.certified 8 (by decide +kernel)⟩

def strip254Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(127/420), (17/56)⟩, ⟨(1/4), (1/2)⟩, strip254From0.certified 9 (by decide +kernel)⟩

def strip254Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 10 (by decide +kernel)⟩

def strip254Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 11 (by decide +kernel)⟩

def strip254Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(5449132231545293/18000000000000000), (17/56)⟩, ⟨0, (1/2)⟩, strip254From0.certified 12 (by decide +kernel)⟩

def strip254Box0 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-183307/100000), (-37627/50000)⟩, (19551/100000), (22481/25000), (45691/100000), (70343/100000), (19551/100000), (13267/100000), (33819056086160578184629273013564531351513334917779/27130634420415746300589369350522742657133750000000), ⟨(2296446777/5000000000), (4714631301/10000000000)⟩, ⟨(-864224919892407/1000000000000000), (-86408402878179/250000000000000)⟩⟩,
   [⟨⟨(127/420), (509/1680)⟩, [strip254Cell0, strip254Cell1, strip254Cell3]⟩,
    ⟨⟨(509/1680), (17/56)⟩, [strip254Cell0, strip254Cell2, strip254Cell4]⟩]⟩

theorem strip254Box0_checked : strip254Box0.check 18 = true := by decide +kernel

def strip254Box1 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-15051/20000), (16399/50000)⟩, (15633/100000), (9187/10000), (4101/10000), (4081/6250), (15633/100000), (10701/100000), (100949334331208496851438584678338871183449306880303/80727147257967760999821614039689518630467500000000), ⟨(2296446777/5000000000), (4691490343/10000000000)⟩, ⟨(-70611621152493/200000000000000), (76935750134857/500000000000000)⟩⟩,
   [⟨⟨(127/420), (509/1680)⟩, [strip254Cell5, strip254Cell6, strip254Cell8, strip254Cell9, strip254Cell10]⟩,
    ⟨⟨(509/1680), (17/56)⟩, [strip254Cell5, strip254Cell7, strip254Cell8, strip254Cell9, strip254Cell10]⟩]⟩

theorem strip254Box1_checked : strip254Box1.check 18 = true := by decide +kernel

def strip254Box2 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(32797/100000), (118283/100000)⟩, (9863/100000), (94781/100000), (9031/25000), (61249/100000), (9863/100000), (6921/100000), (2092310386014456884731635734041174930862275584271/1668386646997553232725441007142399158372500000000), ⟨(2296446777/5000000000), (4657201529/10000000000)⟩, ⟨(75316564945269/500000000000000), (550867768454707/1000000000000000)⟩⟩,
   [⟨⟨(127/420), (5449132231545293/18000000000000000)⟩, [strip254Cell11]⟩,
    ⟨⟨(5449132231545293/18000000000000000), (17/56)⟩, [strip254Cell11, strip254Cell12]⟩]⟩

theorem strip254Box2_checked : strip254Box2.check 18 = true := by decide +kernel

def strip254Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip254Box0, strip254Box0_checked⟩,
   ⟨strip254Box1, strip254Box1_checked⟩,
   ⟨strip254Box2, strip254Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
