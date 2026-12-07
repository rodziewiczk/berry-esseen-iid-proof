module

public import Eighteen.Cover.Strip249

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip249Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From0.certified 0 (by decide +kernel)⟩

def strip249Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), (-3/8)⟩, strip249From0.certified 1 (by decide +kernel)⟩

def strip249Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/8), (-1/4)⟩, strip249From0.certified 2 (by decide +kernel)⟩

def strip249Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/4), 0⟩, strip249From0.certified 3 (by decide +kernel)⟩

def strip249Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(334117624948283/1125000000000000), (25/84)⟩, ⟨0, (1/8)⟩, strip249From0.certified 4 (by decide +kernel)⟩

def strip249Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(83/280), (167299024887361/562500000000000)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 5 (by decide +kernel)⟩

def strip249Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/8)⟩, strip249From0.certified 6 (by decide +kernel)⟩

def strip249Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(83/280), (499/1680)⟩, ⟨(1/8), (3/16)⟩, strip249From0.certified 7 (by decide +kernel)⟩

def strip249Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(499/1680), (25/84)⟩, ⟨(1/8), (3/16)⟩, strip249From0.certified 8 (by decide +kernel)⟩

def strip249Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(83/280), (25/84)⟩, ⟨(3/16), (1/4)⟩, strip249From0.certified 9 (by decide +kernel)⟩

def strip249Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(83/280), (25/84)⟩, ⟨(1/4), (1/2)⟩, strip249From0.certified 10 (by decide +kernel)⟩

def strip249Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(41784326743019/140625000000000), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 11 (by decide +kernel)⟩

def strip249Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(83/280), (26758462203707/90000000000000)⟩, ⟨0, (1/2)⟩, strip249From0.certified 12 (by decide +kernel)⟩

def strip249Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 13 (by decide +kernel)⟩

def strip249Box0 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-183953/100000), (-37869/50000)⟩, (2199/10000), (88757/100000), (1921/4000), (4571/6250), (2199/10000), (1449/10000), (24453173628129354999250347732553849577657887792262549836411/19426409608278731263006881905974189959316720784442000000000), ⟨(570852807/1250000000), (2351906763/5000000000)⟩, ⟨(-432640304774139/500000000000000), (-21617624948283/62500000000000)⟩⟩,
   [⟨⟨(83/280), (334117624948283/1125000000000000)⟩, [strip249Cell0, strip249Cell1, strip249Cell2, strip249Cell3]⟩,
    ⟨⟨(334117624948283/1125000000000000), (25/84)⟩, [strip249Cell0, strip249Cell1, strip249Cell2, strip249Cell3, strip249Cell4]⟩]⟩

theorem strip249Box0_checked : strip249Box0.check 18 = true := by decide +kernel

def strip249Box1 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-75739/100000), (8119/25000)⟩, (15991/100000), (91783/100000), (8367/20000), (33237/50000), (15991/100000), (10719/100000), (7973112119357045217623793237257282471736756291165771332333/6298048787700970135581088956981603488098873832136000000000), ⟨(570852807/1250000000), (145882899/312500000)⟩, ⟨(-11049024887361/31250000000000), (1184423256981/7812500000000)⟩⟩,
   [⟨⟨(83/280), (499/1680)⟩, [strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell9, strip249Cell10]⟩,
    ⟨⟨(499/1680), (41784326743019/140625000000000)⟩, [strip249Cell5, strip249Cell6, strip249Cell8, strip249Cell9, strip249Cell10]⟩,
    ⟨⟨(41784326743019/140625000000000), (167299024887361/562500000000000)⟩, [strip249Cell5, strip249Cell6, strip249Cell8, strip249Cell9, strip249Cell10, strip249Cell11]⟩,
    ⟨⟨(167299024887361/562500000000000), (25/84)⟩, [strip249Cell6, strip249Cell8, strip249Cell9, strip249Cell10, strip249Cell11]⟩]⟩

theorem strip249Box1_checked : strip249Box1.check 18 = true := by decide +kernel

def strip249Box2 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(1299/4000), (12229/10000)⟩, (5267/50000), (94543/100000), (37443/100000), (2513/4000), (5267/50000), (3583/50000), (7628464410908881269112494771433197249538763106031/6008240752379012137170161797113901810672000000000), ⟨(570852807/1250000000), (4635667939/10000000000)⟩, ⟨(741537796293/5000000000000), (56689583226031/100000000000000)⟩⟩,
   [⟨⟨(83/280), (26758462203707/90000000000000)⟩, [strip249Cell12, strip249Cell13]⟩,
    ⟨⟨(26758462203707/90000000000000), (25/84)⟩, [strip249Cell13]⟩]⟩

theorem strip249Box2_checked : strip249Box2.check 18 = true := by decide +kernel

def strip249Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip249Box0, strip249Box0_checked⟩,
   ⟨strip249Box1, strip249Box1_checked⟩,
   ⟨strip249Box2, strip249Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
