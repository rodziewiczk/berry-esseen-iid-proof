module

public import Step15.Cover.Strip255

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip255Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 0 (by decide +kernel)⟩

def strip255Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(17/56), (32/105)⟩, ⟨0, (1/16)⟩, strip255From0.certified 1 (by decide +kernel)⟩

def strip255Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(17/56), (73/240)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 2 (by decide +kernel)⟩

def strip255Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(73/240), (32/105)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 3 (by decide +kernel)⟩

def strip255Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(17/56), (73/240)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 4 (by decide +kernel)⟩

def strip255Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(73/240), (32/105)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 5 (by decide +kernel)⟩

def strip255Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From0.certified 6 (by decide +kernel)⟩

def strip255Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 7 (by decide +kernel)⟩

def strip255Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(17/56), (32/105)⟩, ⟨0, (1/16)⟩, strip255From0.certified 8 (by decide +kernel)⟩

def strip255Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(17/56), (73/240)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 9 (by decide +kernel)⟩

def strip255Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(73/240), (32/105)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 10 (by decide +kernel)⟩

def strip255Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(17/56), (73/240)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 11 (by decide +kernel)⟩

def strip255Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(73/240), (32/105)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 12 (by decide +kernel)⟩

def strip255Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From0.certified 13 (by decide +kernel)⟩

def strip255Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(17/56), (1519517671629867/5000000000000000)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 14 (by decide +kernel)⟩

def strip255Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From0.certified 15 (by decide +kernel)⟩

def strip255Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From16.certified 0 (by decide +kernel)⟩

def strip255Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From16.certified 1 (by decide +kernel)⟩

def strip255Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(17/56), (1520595052448667/5000000000000000)⟩, ⟨(-27/32), (-13/16)⟩, strip255From16.certified 2 (by decide +kernel)⟩

def strip255Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From16.certified 3 (by decide +kernel)⟩

def strip255Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From16.certified 4 (by decide +kernel)⟩

def strip255Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From16.certified 5 (by decide +kernel)⟩

def strip255Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(17/56), (4560328699473439/15000000000000000)⟩, ⟨(1/8), (3/16)⟩, strip255From16.certified 6 (by decide +kernel)⟩

def strip255Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(17/56), (73/240)⟩, ⟨(-13/16), (-3/4)⟩, strip255From16.certified 7 (by decide +kernel)⟩

def strip255Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(73/240), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From16.certified 8 (by decide +kernel)⟩

def strip255Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From16.certified 9 (by decide +kernel)⟩

def strip255Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From16.certified 10 (by decide +kernel)⟩

def strip255Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(17/56), (21267704077071969/70000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip255From16.certified 11 (by decide +kernel)⟩

def strip255Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(21267704077071969/70000000000000000), (1520386296724567/5000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip255From16.certified 12 (by decide +kernel)⟩

def strip255Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(17/56), (2041/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip255From16.certified 13 (by decide +kernel)⟩

def strip255Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(2041/6720), (1021/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip255From16.certified 14 (by decide +kernel)⟩

def strip255Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(17/56), (1021/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip255From16.certified 15 (by decide +kernel)⟩

def strip255Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(1021/3360), (681/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 0 (by decide +kernel)⟩

def strip255Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(681/2240), (73/240)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 1 (by decide +kernel)⟩

def strip255Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(1021/3360), (73/240)⟩, ⟨(-51/64), (-25/32)⟩, strip255From32.certified 2 (by decide +kernel)⟩

def strip255Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(17/56), (73/240)⟩, ⟨(-25/32), (-3/4)⟩, strip255From32.certified 3 (by decide +kernel)⟩

def strip255Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(73/240), (409/1344)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 4 (by decide +kernel)⟩

def strip255Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(409/1344), (341/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 5 (by decide +kernel)⟩

def strip255Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(73/240), (341/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip255From32.certified 6 (by decide +kernel)⟩

def strip255Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(341/1120), (2047/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 7 (by decide +kernel)⟩

def strip255Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(2047/6720), (32/105)⟩, ⟨(-13/16), (-51/64)⟩, strip255From32.certified 8 (by decide +kernel)⟩

def strip255Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(341/1120), (32/105)⟩, ⟨(-51/64), (-25/32)⟩, strip255From32.certified 9 (by decide +kernel)⟩

def strip255Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(73/240), (32/105)⟩, ⟨(-25/32), (-3/4)⟩, strip255From32.certified 10 (by decide +kernel)⟩

def strip255Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From32.certified 11 (by decide +kernel)⟩

def strip255Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From32.certified 12 (by decide +kernel)⟩

def strip255Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From32.certified 13 (by decide +kernel)⟩

def strip255Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From32.certified 14 (by decide +kernel)⟩

def strip255Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From32.certified 15 (by decide +kernel)⟩

def strip255Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/2)⟩, strip255From48.certified 0 (by decide +kernel)⟩

def strip255Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(17/56), (571279585890071/1875000000000000)⟩, ⟨(-1/2), (-1/4)⟩, strip255From48.certified 1 (by decide +kernel)⟩

def strip255Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/4), 0⟩, strip255From48.certified 2 (by decide +kernel)⟩

def strip255Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/2)⟩, strip255From48.certified 3 (by decide +kernel)⟩

def strip255Box0 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-41333/25000), (-19687/25000)⟩, (17657/100000), (17787/20000), (47951/100000), (73923/100000), (17657/100000), (1581/12500), (18974910656303952477738702451841502549360376427071841203938457/15212947428260624914789000053685468257598708333636400000000000), ⟨(4597997567/10000000000), (945840197/2000000000)⟩, ⟨(-39094412862601/50000000000000), (-90520778101529/250000000000000)⟩⟩,
   [⟨⟨(17/56), (73/240)⟩, [strip255Cell0, strip255Cell1, strip255Cell2, strip255Cell4, strip255Cell6]⟩,
    ⟨⟨(73/240), (32/105)⟩, [strip255Cell0, strip255Cell1, strip255Cell3, strip255Cell5, strip255Cell6]⟩]⟩

theorem strip255Box0_checked : strip255Box0.check 15 = true := by decide +kernel

def strip255Box1 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-31999/20000), (-19687/25000)⟩, (3457/20000), (89273/100000), (23491/50000), (72573/100000), (3457/20000), (11809/100000), (1919366155209454150112394337006377533755156270914289234380661/1544306716837863572716972249427831268951549801724153125000000), ⟨(4597997567/10000000000), (18906313/40000000)⟩, ⟨(-604983109687/800000000000), (-90520778101529/250000000000000)⟩⟩,
   [⟨⟨(17/56), (73/240)⟩, [strip255Cell7, strip255Cell8, strip255Cell9, strip255Cell11, strip255Cell13]⟩,
    ⟨⟨(73/240), (32/105)⟩, [strip255Cell7, strip255Cell8, strip255Cell10, strip255Cell12, strip255Cell13]⟩]⟩

theorem strip255Box1_checked : strip255Box1.check 15 = true := by decide +kernel

def strip255Box2 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (15199/100000), (45187/50000), (10403/25000), (65421/100000), (15199/100000), (10687/100000), (2167207133379629532883825142754919707092629087513519632138841/1736204500253438417000570433843948941438200705429762500000000), ⟨(4597997567/10000000000), (4711844149/10000000000)⟩, ⟨(-371053014889601/1000000000000000), (184218970693453/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (1519517671629867/5000000000000000)⟩, [strip255Cell14, strip255Cell15, strip255Cell16, strip255Cell17]⟩,
    ⟨⟨(1519517671629867/5000000000000000), (32/105)⟩, [strip255Cell15, strip255Cell16, strip255Cell17]⟩]⟩

theorem strip255Box2_checked : strip255Box2.check 15 = true := by decide +kernel

def strip255Box3 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (10513/50000), (5417/6250), (50773/100000), (19021/25000), (10513/50000), (1909/12500), (42083/32000), ⟨(4597997567/10000000000), (4752887749/10000000000)⟩, ⟨(-374285157346001/1000000000000000), (185823652322653/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (1520595052448667/5000000000000000)⟩, [strip255Cell18, strip255Cell19, strip255Cell20, strip255Cell21]⟩,
    ⟨⟨(1520595052448667/5000000000000000), (32/105)⟩, [strip255Cell19, strip255Cell20, strip255Cell21]⟩]⟩

theorem strip255Box3_checked : strip255Box3.check 15 = true := by decide +kernel

def strip255Box4 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (9197/50000), (88439/100000), (47619/100000), (72179/100000), (9197/50000), (1301/10000), (12451266571973789553853820478754923452394903096265760991345619/9993302958701569665121938894387841587232884757160050000000000), ⟨(4597997567/10000000000), (4734392811/10000000000)⟩, ⟨(-372828699473439/1000000000000000), (185100555731667/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (4560328699473439/15000000000000000)⟩, [strip255Cell22, strip255Cell23, strip255Cell25, strip255Cell26]⟩,
    ⟨⟨(4560328699473439/15000000000000000), (73/240)⟩, [strip255Cell23, strip255Cell25, strip255Cell26]⟩,
    ⟨⟨(73/240), (32/105)⟩, [strip255Cell24, strip255Cell25, strip255Cell26]⟩]⟩

theorem strip255Box4_checked : strip255Box4.check 15 = true := by decide +kernel

def strip255Box5 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-78749/100000), (-49287/100000)⟩, (19893/100000), (87837/100000), (41941/100000), (73211/100000), (19893/100000), (13529/100000), (119527/96000), ⟨(4597997567/10000000000), (4744935049/10000000000)⟩, ⟨(-373658890173701/1000000000000000), (-226621506084729/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (2041/6720)⟩, [strip255Cell27, strip255Cell29, strip255Cell31, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(2041/6720), (21267704077071969/70000000000000000)⟩, [strip255Cell27, strip255Cell30, strip255Cell31, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(21267704077071969/70000000000000000), (1021/3360)⟩, [strip255Cell28, strip255Cell30, strip255Cell31, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(1021/3360), (681/2240)⟩, [strip255Cell28, strip255Cell32, strip255Cell34, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(681/2240), (1520386296724567/5000000000000000)⟩, [strip255Cell28, strip255Cell33, strip255Cell34, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(1520386296724567/5000000000000000), (73/240)⟩, [strip255Cell33, strip255Cell34, strip255Cell35, strip255Cell43]⟩,
    ⟨⟨(73/240), (409/1344)⟩, [strip255Cell36, strip255Cell38, strip255Cell42, strip255Cell43]⟩,
    ⟨⟨(409/1344), (341/1120)⟩, [strip255Cell37, strip255Cell38, strip255Cell42, strip255Cell43]⟩,
    ⟨⟨(341/1120), (2047/6720)⟩, [strip255Cell39, strip255Cell41, strip255Cell42, strip255Cell43]⟩,
    ⟨⟨(2047/6720), (32/105)⟩, [strip255Cell40, strip255Cell41, strip255Cell42, strip255Cell43]⟩]⟩

theorem strip255Box5_checked : strip255Box5.check 15 = true := by decide +kernel

def strip255Box6 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (20093/100000), (43849/50000), (41631/100000), (72777/100000), (20093/100000), (2733/20000), (119527/96000), ⟨(4597997567/10000000000), (593292481/1250000000)⟩, ⟨(-3655274975441/15625000000000), (-45579949881671/500000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell44]⟩]⟩

theorem strip255Box6_checked : strip255Box6.check 15 = true := by decide +kernel

def strip255Box7 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-19827/100000), (39097/100000)⟩, (2423/12500), (8811/10000), (41361/100000), (2258/3125), (2423/12500), (3297/25000), (119527/96000), ⟨(4597997567/10000000000), (2370678979/5000000000)⟩, ⟨(-47003452116633/500000000000000), (92686436041963/500000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell45, strip255Cell46]⟩]⟩

theorem strip255Box7_checked : strip255Box7.check 15 = true := by decide +kernel

def strip255Box8 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(4887/12500), (147617/100000)⟩, (8473/50000), (89401/100000), (1883/4000), (9091/12500), (8473/50000), (3021/25000), (56317039509341686176004147297908290296442077364382500464734859/45143816518601212334892060749258910160703224386073050000000000), ⟨(4597997567/10000000000), (4724186909/10000000000)⟩, ⟨(22470414109929/125000000000000), (697370298945853/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell47, strip255Cell48]⟩]⟩

theorem strip255Box8_checked : strip255Box8.check 15 = true := by decide +kernel

def strip255Box9 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(4887/12500), (77011/50000)⟩, (10543/50000), (347/400), (25593/50000), (77103/100000), (10543/50000), (2909/20000), (28267388921960866579374078957043690198500274073938957272737/22814614291905005830402829578134697910436042113850000000000), ⟨(4597997567/10000000000), (4753308527/10000000000)⟩, ⟨(22470414109929/125000000000000), (366057042972797/500000000000000)⟩⟩,
   [⟨⟨(17/56), (571279585890071/1875000000000000)⟩, [strip255Cell49, strip255Cell50, strip255Cell51]⟩,
    ⟨⟨(571279585890071/1875000000000000), (32/105)⟩, [strip255Cell50, strip255Cell51]⟩]⟩

theorem strip255Box9_checked : strip255Box9.check 15 = true := by decide +kernel

def strip255Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip255Box0, strip255Box0_checked⟩,
   ⟨strip255Box1, strip255Box1_checked⟩,
   ⟨strip255Box2, strip255Box2_checked⟩,
   ⟨strip255Box3, strip255Box3_checked⟩,
   ⟨strip255Box4, strip255Box4_checked⟩,
   ⟨strip255Box5, strip255Box5_checked⟩,
   ⟨strip255Box6, strip255Box6_checked⟩,
   ⟨strip255Box7, strip255Box7_checked⟩,
   ⟨strip255Box8, strip255Box8_checked⟩,
   ⟨strip255Box9, strip255Box9_checked⟩]

end Sharp.Step15.CountPlacement
