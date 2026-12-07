module

public import Step15.Cover.Strip246

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip246Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 0 (by decide +kernel)⟩

def strip246Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/16)⟩, strip246From0.certified 1 (by decide +kernel)⟩

def strip246Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(41/140), (247/840)⟩, ⟨(-1/2), (-3/8)⟩, strip246From0.certified 2 (by decide +kernel)⟩

def strip246Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(41/140), (493/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip246From0.certified 3 (by decide +kernel)⟩

def strip246Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(493/1680), (247/840)⟩, ⟨(-3/8), (-5/16)⟩, strip246From0.certified 4 (by decide +kernel)⟩

def strip246Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(41/140), (197/672)⟩, ⟨(-5/16), (-9/32)⟩, strip246From0.certified 5 (by decide +kernel)⟩

def strip246Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(197/672), (493/1680)⟩, ⟨(-5/16), (-9/32)⟩, strip246From0.certified 6 (by decide +kernel)⟩

def strip246Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(41/140), (493/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip246From0.certified 7 (by decide +kernel)⟩

def strip246Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(493/1680), (47/160)⟩, ⟨(-5/16), (-9/32)⟩, strip246From0.certified 8 (by decide +kernel)⟩

def strip246Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(47/160), (247/840)⟩, ⟨(-5/16), (-9/32)⟩, strip246From0.certified 9 (by decide +kernel)⟩

def strip246Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(493/1680), (247/840)⟩, ⟨(-9/32), (-1/4)⟩, strip246From0.certified 10 (by decide +kernel)⟩

def strip246Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(41/140), (493/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip246From0.certified 11 (by decide +kernel)⟩

def strip246Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(493/1680), (247/840)⟩, ⟨(-1/4), (-3/16)⟩, strip246From0.certified 12 (by decide +kernel)⟩

def strip246Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(41/140), (247/840)⟩, ⟨(-3/16), (-1/8)⟩, strip246From0.certified 13 (by decide +kernel)⟩

def strip246Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(41/140), (247/840)⟩, ⟨(-1/8), 0⟩, strip246From0.certified 14 (by decide +kernel)⟩

def strip246Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/16)⟩, strip246From0.certified 15 (by decide +kernel)⟩

def strip246Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/8)⟩, strip246From16.certified 0 (by decide +kernel)⟩

def strip246Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/8), (3/16)⟩, strip246From16.certified 1 (by decide +kernel)⟩

def strip246Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From16.certified 2 (by decide +kernel)⟩

def strip246Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(41/140), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From16.certified 3 (by decide +kernel)⟩

def strip246Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From16.certified 4 (by decide +kernel)⟩

def strip246Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From16.certified 5 (by decide +kernel)⟩

def strip246Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/4)⟩, strip246From16.certified 6 (by decide +kernel)⟩

def strip246Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(41/140), (247/840)⟩, ⟨(1/4), (1/2)⟩, strip246From16.certified 7 (by decide +kernel)⟩

def strip246Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From16.certified 8 (by decide +kernel)⟩

def strip246Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/16)⟩, strip246From16.certified 9 (by decide +kernel)⟩

def strip246Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/16), (1/8)⟩, strip246From16.certified 10 (by decide +kernel)⟩

def strip246Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/16), (1/8)⟩, strip246From16.certified 11 (by decide +kernel)⟩

def strip246Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(41/140), (197/672)⟩, ⟨(1/8), (5/32)⟩, strip246From16.certified 12 (by decide +kernel)⟩

def strip246Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(197/672), (493/1680)⟩, ⟨(1/8), (5/32)⟩, strip246From16.certified 13 (by decide +kernel)⟩

def strip246Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(41/140), (493/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip246From16.certified 14 (by decide +kernel)⟩

def strip246Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(493/1680), (47/160)⟩, ⟨(1/8), (5/32)⟩, strip246From16.certified 15 (by decide +kernel)⟩

def strip246Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(47/160), (247/840)⟩, ⟨(1/8), (5/32)⟩, strip246From32.certified 0 (by decide +kernel)⟩

def strip246Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(493/1680), (247/840)⟩, ⟨(-27/32), (-13/16)⟩, strip246From32.certified 1 (by decide +kernel)⟩

def strip246Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(41/140), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From32.certified 2 (by decide +kernel)⟩

def strip246Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From32.certified 3 (by decide +kernel)⟩

def strip246Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From32.certified 4 (by decide +kernel)⟩

def strip246Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/16)⟩, strip246From32.certified 5 (by decide +kernel)⟩

def strip246Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/16), (1/8)⟩, strip246From32.certified 6 (by decide +kernel)⟩

def strip246Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/16), (1/8)⟩, strip246From32.certified 7 (by decide +kernel)⟩

def strip246Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/8), (3/16)⟩, strip246From32.certified 8 (by decide +kernel)⟩

def strip246Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From32.certified 9 (by decide +kernel)⟩

def strip246Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(41/140), (493/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip246From32.certified 10 (by decide +kernel)⟩

def strip246Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(493/1680), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From32.certified 11 (by decide +kernel)⟩

def strip246Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From32.certified 12 (by decide +kernel)⟩

def strip246Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From32.certified 13 (by decide +kernel)⟩

def strip246Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/16)⟩, strip246From32.certified 14 (by decide +kernel)⟩

def strip246Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/16), (1/8)⟩, strip246From32.certified 15 (by decide +kernel)⟩

def strip246Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/16), (1/8)⟩, strip246From48.certified 0 (by decide +kernel)⟩

def strip246Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/8), (3/16)⟩, strip246From48.certified 1 (by decide +kernel)⟩

def strip246Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From48.certified 2 (by decide +kernel)⟩

def strip246Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(41/140), (197/672)⟩, ⟨(-13/16), (-25/32)⟩, strip246From48.certified 3 (by decide +kernel)⟩

def strip246Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(197/672), (493/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip246From48.certified 4 (by decide +kernel)⟩

def strip246Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(41/140), (493/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip246From48.certified 5 (by decide +kernel)⟩

def strip246Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(493/1680), (47/160)⟩, ⟨(-13/16), (-25/32)⟩, strip246From48.certified 6 (by decide +kernel)⟩

def strip246Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(47/160), (247/840)⟩, ⟨(-13/16), (-25/32)⟩, strip246From48.certified 7 (by decide +kernel)⟩

def strip246Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(493/1680), (247/840)⟩, ⟨(-25/32), (-3/4)⟩, strip246From48.certified 8 (by decide +kernel)⟩

def strip246Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From48.certified 9 (by decide +kernel)⟩

def strip246Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From48.certified 10 (by decide +kernel)⟩

def strip246Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), (-1/4)⟩, strip246From48.certified 11 (by decide +kernel)⟩

def strip246Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/4), 0⟩, strip246From48.certified 12 (by decide +kernel)⟩

def strip246Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/2)⟩, strip246From48.certified 13 (by decide +kernel)⟩

def strip246Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), (-1/4)⟩, strip246From48.certified 14 (by decide +kernel)⟩

def strip246Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/4), 0⟩, strip246From48.certified 15 (by decide +kernel)⟩

def strip246Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/2)⟩, strip246From64.certified 0 (by decide +kernel)⟩

def strip246Box0 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-168509/100000), (-19687/25000)⟩, (9779/50000), (87911/100000), (51113/100000), (15647/20000), (9779/50000), (169/1250), (42505087094219374178938535055635604679093264259795703072349/33406050994826395685166110530296750576915186809040000000000), ⟨(455073441/1000000000), (29356529/62500000)⟩, ⟨(-4946839345261/6250000000000), (-8959030832967/25000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell0, strip246Cell1]⟩]⟩

theorem strip246Box0_checked : strip246Box0.check 15 = true := by decide +kernel

def strip246Box1 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-21409/12500), (-19687/25000)⟩, (24361/100000), (42347/50000), (56103/100000), (16703/20000), (24361/100000), (8197/50000), (192723954094151013639001265062206227280981959188443/152811433499009884829472042713515586306180000000000), ⟨(455073441/1000000000), (2365503559/5000000000)⟩, ⟨(-50643065694631/62500000000000), (-8959030832967/25000000000000)⟩⟩,
   [⟨⟨(41/140), (197/672)⟩, [strip246Cell2, strip246Cell3, strip246Cell5, strip246Cell7, strip246Cell11, strip246Cell13, strip246Cell14, strip246Cell15]⟩,
    ⟨⟨(197/672), (493/1680)⟩, [strip246Cell2, strip246Cell3, strip246Cell6, strip246Cell7, strip246Cell11, strip246Cell13, strip246Cell14, strip246Cell15]⟩,
    ⟨⟨(493/1680), (47/160)⟩, [strip246Cell2, strip246Cell4, strip246Cell8, strip246Cell10, strip246Cell12, strip246Cell13, strip246Cell14, strip246Cell15]⟩,
    ⟨⟨(47/160), (247/840)⟩, [strip246Cell2, strip246Cell4, strip246Cell9, strip246Cell10, strip246Cell12, strip246Cell13, strip246Cell14, strip246Cell15]⟩]⟩

theorem strip246Box1_checked : strip246Box1.check 15 = true := by decide +kernel

def strip246Box2 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (15953/100000), (90113/100000), (43097/100000), (33651/50000), (15953/100000), (10703/100000), (761889181237866697293835065555296945265171164857470231992393/597673729799318196397326953066599096275262111837680000000000), ⟨(455073441/1000000000), (2335695561/5000000000)⟩, ⟨(-183933689733189/500000000000000), (91318689348417/500000000000000)⟩⟩,
   [⟨⟨(41/140), (493/1680)⟩, [strip246Cell16, strip246Cell17, strip246Cell19, strip246Cell20, strip246Cell21]⟩,
    ⟨⟨(493/1680), (247/840)⟩, [strip246Cell16, strip246Cell18, strip246Cell19, strip246Cell20, strip246Cell21]⟩]⟩

theorem strip246Box2_checked : strip246Box2.check 15 = true := by decide +kernel

def strip246Box3 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (3649/25000), (90973/100000), (44491/100000), (33099/50000), (3649/25000), (5007/50000), (12961/9600), ⟨(455073441/1000000000), (4661698011/10000000000)⟩, ⟨(-367104056668239/1000000000000000), (182258407136067/1000000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell22, strip246Cell23, strip246Cell24]⟩]⟩

theorem strip246Box3_checked : strip246Box3.check 15 = true := by decide +kernel

def strip246Box4 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (1089/5000), (21707/25000), (51141/100000), (7801/10000), (1089/5000), (14823/100000), (12961/9600), ⟨(455073441/1000000000), (29454919/62500000)⟩, ⟨(-2319545416331/6250000000000), (1151598968143/6250000000000)⟩⟩,
   [⟨⟨(41/140), (197/672)⟩, [strip246Cell25, strip246Cell26, strip246Cell28, strip246Cell30, strip246Cell34, strip246Cell35, strip246Cell36]⟩,
    ⟨⟨(197/672), (493/1680)⟩, [strip246Cell25, strip246Cell26, strip246Cell29, strip246Cell30, strip246Cell34, strip246Cell35, strip246Cell36]⟩,
    ⟨⟨(493/1680), (47/160)⟩, [strip246Cell25, strip246Cell27, strip246Cell31, strip246Cell33, strip246Cell34, strip246Cell35, strip246Cell36]⟩,
    ⟨⟨(47/160), (247/840)⟩, [strip246Cell25, strip246Cell27, strip246Cell32, strip246Cell33, strip246Cell34, strip246Cell35, strip246Cell36]⟩]⟩

theorem strip246Box4_checked : strip246Box4.check 15 = true := by decide +kernel

def strip246Box5 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (9297/50000), (88549/100000), (12193/25000), (73789/100000), (9297/50000), (12537/100000), (10156620485089139834101001987669136042088394485315498076099/7985651294917130839931914694546215497232176812980000000000), ⟨(455073441/1000000000), (4690198469/10000000000)⟩, ⟨(-369348439235281/1000000000000000), (183372689542493/1000000000000000)⟩⟩,
   [⟨⟨(41/140), (493/1680)⟩, [strip246Cell37, strip246Cell38, strip246Cell40, strip246Cell42, strip246Cell44, strip246Cell45]⟩,
    ⟨⟨(493/1680), (247/840)⟩, [strip246Cell37, strip246Cell39, strip246Cell41, strip246Cell43, strip246Cell44, strip246Cell45]⟩]⟩

theorem strip246Box5_checked : strip246Box5.check 15 = true := by decide +kernel

def strip246Box6 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (10039/50000), (87859/100000), (40903/100000), (71977/100000), (10039/50000), (6519/50000), (15361/12000), ⟨(455073441/1000000000), (940146691/2000000000)⟩, ⟨(-74035611769559/200000000000000), (36756915178027/200000000000000)⟩⟩,
   [⟨⟨(41/140), (197/672)⟩, [strip246Cell46, strip246Cell47, strip246Cell49, strip246Cell51, strip246Cell53, strip246Cell57, strip246Cell58]⟩,
    ⟨⟨(197/672), (493/1680)⟩, [strip246Cell46, strip246Cell47, strip246Cell49, strip246Cell52, strip246Cell53, strip246Cell57, strip246Cell58]⟩,
    ⟨⟨(493/1680), (47/160)⟩, [strip246Cell46, strip246Cell48, strip246Cell50, strip246Cell54, strip246Cell56, strip246Cell57, strip246Cell58]⟩,
    ⟨⟨(47/160), (247/840)⟩, [strip246Cell46, strip246Cell48, strip246Cell50, strip246Cell55, strip246Cell56, strip246Cell57, strip246Cell58]⟩]⟩

theorem strip246Box6_checked : strip246Box6.check 15 = true := by decide +kernel

def strip246Box7 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(4887/12500), (156941/100000)⟩, (22607/100000), (8581/10000), (2189/4000), (82033/100000), (22607/100000), (797/5000), (3340675188094845575053251642021385171888598186542136888781007/2629716545636438986844882185599201233887905547750320000000000), ⟨(455073441/1000000000), (4718632749/10000000000)⟩, ⟨(2223943906167/12500000000000), (740546942260809/1000000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell59, strip246Cell60, strip246Cell61]⟩]⟩

theorem strip246Box7_checked : strip246Box7.check 15 = true := by decide +kernel

def strip246Box8 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(4887/12500), (156203/100000)⟩, (21071/100000), (86993/100000), (10179/20000), (77183/100000), (21071/100000), (13949/100000), (360145917150415167182786099270483103418039520401004965241/284575525854297748121065747829276187886081726097500000000), ⟨(455073441/1000000000), (4707769643/10000000000)⟩, ⟨(2223943906167/12500000000000), (735367741545529/1000000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell62, strip246Cell63, strip246Cell64]⟩]⟩

theorem strip246Box8_checked : strip246Box8.check 15 = true := by decide +kernel

def strip246Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip246Box0, strip246Box0_checked⟩,
   ⟨strip246Box1, strip246Box1_checked⟩,
   ⟨strip246Box2, strip246Box2_checked⟩,
   ⟨strip246Box3, strip246Box3_checked⟩,
   ⟨strip246Box4, strip246Box4_checked⟩,
   ⟨strip246Box5, strip246Box5_checked⟩,
   ⟨strip246Box6, strip246Box6_checked⟩,
   ⟨strip246Box7, strip246Box7_checked⟩,
   ⟨strip246Box8, strip246Box8_checked⟩]

end Sharp.Step15.CountPlacement
