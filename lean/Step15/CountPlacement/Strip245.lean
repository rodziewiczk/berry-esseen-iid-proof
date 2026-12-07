module

public import Step15.Cover.Strip245

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip245Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/2), (-1/4)⟩, strip245From0.certified 0 (by decide +kernel)⟩

def strip245Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/4), 0⟩, strip245From0.certified 1 (by decide +kernel)⟩

def strip245Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/16)⟩, strip245From0.certified 2 (by decide +kernel)⟩

def strip245Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 3 (by decide +kernel)⟩

def strip245Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/8)⟩, strip245From0.certified 4 (by decide +kernel)⟩

def strip245Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/2), (-3/8)⟩, strip245From0.certified 5 (by decide +kernel)⟩

def strip245Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(7/24), (41/140)⟩, ⟨(-3/8), (-1/4)⟩, strip245From0.certified 6 (by decide +kernel)⟩

def strip245Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/4), 0⟩, strip245From0.certified 7 (by decide +kernel)⟩

def strip245Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/16)⟩, strip245From0.certified 8 (by decide +kernel)⟩

def strip245Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/8)⟩, strip245From0.certified 9 (by decide +kernel)⟩

def strip245Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 10 (by decide +kernel)⟩

def strip245Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 11 (by decide +kernel)⟩

def strip245Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From0.certified 12 (by decide +kernel)⟩

def strip245Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(7/24), (41/140)⟩, ⟨(1/4), (1/2)⟩, strip245From0.certified 13 (by decide +kernel)⟩

def strip245Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 14 (by decide +kernel)⟩

def strip245Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/4)⟩, strip245From0.certified 15 (by decide +kernel)⟩

def strip245Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(7/24), (41/140)⟩, ⟨(1/4), (1/2)⟩, strip245From16.certified 0 (by decide +kernel)⟩

def strip245Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From16.certified 1 (by decide +kernel)⟩

def strip245Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/16)⟩, strip245From16.certified 2 (by decide +kernel)⟩

def strip245Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/16), (1/8)⟩, strip245From16.certified 3 (by decide +kernel)⟩

def strip245Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/16), (1/8)⟩, strip245From16.certified 4 (by decide +kernel)⟩

def strip245Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(7/24), (327/1120)⟩, ⟨(1/8), (5/32)⟩, strip245From16.certified 5 (by decide +kernel)⟩

def strip245Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(327/1120), (491/1680)⟩, ⟨(1/8), (5/32)⟩, strip245From16.certified 6 (by decide +kernel)⟩

def strip245Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(7/24), (491/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip245From16.certified 7 (by decide +kernel)⟩

def strip245Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(491/1680), (983/3360)⟩, ⟨(1/8), (5/32)⟩, strip245From16.certified 8 (by decide +kernel)⟩

def strip245Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(983/3360), (41/140)⟩, ⟨(1/8), (5/32)⟩, strip245From16.certified 9 (by decide +kernel)⟩

def strip245Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(491/1680), (41/140)⟩, ⟨(-27/32), (-13/16)⟩, strip245From16.certified 10 (by decide +kernel)⟩

def strip245Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From16.certified 11 (by decide +kernel)⟩

def strip245Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From16.certified 12 (by decide +kernel)⟩

def strip245Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From16.certified 13 (by decide +kernel)⟩

def strip245Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/16)⟩, strip245From16.certified 14 (by decide +kernel)⟩

def strip245Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/16), (1/8)⟩, strip245From16.certified 15 (by decide +kernel)⟩

def strip245Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/16), (1/8)⟩, strip245From32.certified 0 (by decide +kernel)⟩

def strip245Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (3/16)⟩, strip245From32.certified 1 (by decide +kernel)⟩

def strip245Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From32.certified 2 (by decide +kernel)⟩

def strip245Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(7/24), (491/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip245From32.certified 3 (by decide +kernel)⟩

def strip245Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(491/1680), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From32.certified 4 (by decide +kernel)⟩

def strip245Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From32.certified 5 (by decide +kernel)⟩

def strip245Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From32.certified 6 (by decide +kernel)⟩

def strip245Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/16)⟩, strip245From32.certified 7 (by decide +kernel)⟩

def strip245Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/16), (1/8)⟩, strip245From32.certified 8 (by decide +kernel)⟩

def strip245Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/16), (1/8)⟩, strip245From32.certified 9 (by decide +kernel)⟩

def strip245Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (5/32)⟩, strip245From32.certified 10 (by decide +kernel)⟩

def strip245Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(2190137019571459/7500000000000000), (491/1680)⟩, ⟨(5/32), (3/16)⟩, strip245From32.certified 11 (by decide +kernel)⟩

def strip245Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (5/32)⟩, strip245From32.certified 12 (by decide +kernel)⟩

def strip245Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(491/1680), (983/3360)⟩, ⟨(5/32), (11/64)⟩, strip245From32.certified 13 (by decide +kernel)⟩

def strip245Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(983/3360), (41/140)⟩, ⟨(5/32), (11/64)⟩, strip245From32.certified 14 (by decide +kernel)⟩

def strip245Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (3/16)⟩, strip245From32.certified 15 (by decide +kernel)⟩

def strip245Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From48.certified 0 (by decide +kernel)⟩

def strip245Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From48.certified 1 (by decide +kernel)⟩

def strip245Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From48.certified 2 (by decide +kernel)⟩

def strip245Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (3/16)⟩, strip245From48.certified 3 (by decide +kernel)⟩

def strip245Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From48.certified 4 (by decide +kernel)⟩

def strip245Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From48.certified 5 (by decide +kernel)⟩

def strip245Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From48.certified 6 (by decide +kernel)⟩

def strip245Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From48.certified 7 (by decide +kernel)⟩

def strip245Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From48.certified 8 (by decide +kernel)⟩

def strip245Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), (-1/4)⟩, strip245From48.certified 9 (by decide +kernel)⟩

def strip245Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/4), 0⟩, strip245From48.certified 10 (by decide +kernel)⟩

def strip245Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/2)⟩, strip245From48.certified 11 (by decide +kernel)⟩

def strip245Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From48.certified 12 (by decide +kernel)⟩

def strip245Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/2)⟩, strip245From48.certified 13 (by decide +kernel)⟩

def strip245Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From48.certified 14 (by decide +kernel)⟩

def strip245Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/2)⟩, strip245From48.certified 15 (by decide +kernel)⟩

def strip245Box0 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-84313/50000), (-19687/25000)⟩, (19771/100000), (87793/100000), (51521/100000), (39361/50000), (19771/100000), (13627/100000), (459223274528289691421031900275805439779983345141696277290303/360077212678068123740718624188980805184401809550200000000000), ⟨(2272648357/5000000000), (4693319757/10000000000)⟩, ⟨(-395707868671941/500000000000000), (-44741628204259/125000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell0, strip245Cell1, strip245Cell2]⟩]⟩

theorem strip245Box0_checked : strip245Box0.check 15 = true := by decide +kernel

def strip245Box1 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-160197/100000), (-19687/25000)⟩, (16667/100000), (89839/100000), (2979/6250), (7373/10000), (16667/100000), (11123/100000), (5763549406012282395642761248962610572613224959233929383899/4515494067635466430453351096528273079974418603400000000000), ⟨(2272648357/5000000000), (2335611109/5000000000)⟩, ⟨(-374157892828473/500000000000000), (-44741628204259/125000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell3, strip245Cell4]⟩]⟩

theorem strip245Box1_checked : strip245Box1.check 15 = true := by decide +kernel

def strip245Box2 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-34409/20000), (-19687/25000)⟩, (21739/100000), (87213/100000), (9157/20000), (79389/100000), (21739/100000), (6891/50000), (15361/12000), ⟨(2272648357/5000000000), (4707276319/10000000000)⟩, ⟨(-161972670860471/200000000000000), (-44741628204259/125000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell5, strip245Cell6, strip245Cell7, strip245Cell8]⟩]⟩

theorem strip245Box2_checked : strip245Box2.check 15 = true := by decide +kernel

def strip245Box3 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-78749/100000), (39097/100000)⟩, (7913/50000), (45103/50000), (42887/100000), (67001/100000), (7913/50000), (10561/100000), (30315362726850939407618876380858122927452770725867116987312127/23719918373290536084194838714275485824846951674381800000000000), ⟨(2272648357/5000000000), (2332608537/5000000000)⟩, ⟨(-183690589680213/500000000000000), (91197995971089/500000000000000)⟩⟩,
   [⟨⟨(7/24), (491/1680)⟩, [strip245Cell9, strip245Cell10, strip245Cell12, strip245Cell13, strip245Cell14]⟩,
    ⟨⟨(491/1680), (41/140)⟩, [strip245Cell9, strip245Cell11, strip245Cell12, strip245Cell13, strip245Cell14]⟩]⟩

theorem strip245Box3_checked : strip245Box3.check 15 = true := by decide +kernel

def strip245Box4 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-78749/100000), (39097/100000)⟩, (2907/20000), (22757/25000), (22253/50000), (8279/12500), (2907/20000), (397/4000), (12961/9600), ⟨(2272648357/5000000000), (2327991821/5000000000)⟩, ⟨(-183327027911929/500000000000000), (91017496225637/500000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell15, strip245Cell16, strip245Cell17]⟩]⟩

theorem strip245Box4_checked : strip245Box4.check 15 = true := by decide +kernel

def strip245Box5 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-78749/100000), (39097/100000)⟩, (2753/12500), (86693/100000), (25821/50000), (78507/100000), (2753/12500), (3737/25000), (12961/9600), ⟨(2272648357/5000000000), (4709294039/10000000000)⟩, ⟨(-370852196277211/1000000000000000), (184119269042783/1000000000000000)⟩⟩,
   [⟨⟨(7/24), (327/1120)⟩, [strip245Cell18, strip245Cell19, strip245Cell21, strip245Cell23, strip245Cell27, strip245Cell28, strip245Cell29]⟩,
    ⟨⟨(327/1120), (491/1680)⟩, [strip245Cell18, strip245Cell19, strip245Cell22, strip245Cell23, strip245Cell27, strip245Cell28, strip245Cell29]⟩,
    ⟨⟨(491/1680), (983/3360)⟩, [strip245Cell18, strip245Cell20, strip245Cell24, strip245Cell26, strip245Cell27, strip245Cell28, strip245Cell29]⟩,
    ⟨⟨(983/3360), (41/140)⟩, [strip245Cell18, strip245Cell20, strip245Cell25, strip245Cell26, strip245Cell27, strip245Cell28, strip245Cell29]⟩]⟩

theorem strip245Box5_checked : strip245Box5.check 15 = true := by decide +kernel

def strip245Box6 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-78749/100000), (39097/100000)⟩, (18421/100000), (88623/100000), (46517/100000), (14167/20000), (18421/100000), (6157/50000), (950945693032711862496228872237910779077011022681944549762003/745767501178114982452640044987516970340304490445200000000000), ⟨(2272648357/5000000000), (585465231/1250000000)⟩, ⟨(-46104801476019/125000000000000), (22889934136407/125000000000000)⟩⟩,
   [⟨⟨(7/24), (491/1680)⟩, [strip245Cell30, strip245Cell31, strip245Cell33, strip245Cell35, strip245Cell37, strip245Cell38]⟩,
    ⟨⟨(491/1680), (41/140)⟩, [strip245Cell30, strip245Cell32, strip245Cell34, strip245Cell36, strip245Cell37, strip245Cell38]⟩]⟩

theorem strip245Box6_checked : strip245Box6.check 15 = true := by decide +kernel

def strip245Box7 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-78749/100000), (-49287/100000)⟩, (21169/100000), (87351/100000), (2689/6250), (37631/50000), (21169/100000), (6837/50000), (15361/12000), ⟨(2272648357/5000000000), (4703238283/10000000000)⟩, ⟨(-370375311547967/1000000000000000), (-112012019571459/500000000000000)⟩⟩,
   [⟨⟨(7/24), (2190137019571459/7500000000000000)⟩, [strip245Cell39, strip245Cell40, strip245Cell42]⟩,
    ⟨⟨(2190137019571459/7500000000000000), (491/1680)⟩, [strip245Cell39, strip245Cell40, strip245Cell42, strip245Cell43]⟩,
    ⟨⟨(491/1680), (983/3360)⟩, [strip245Cell39, strip245Cell41, strip245Cell44, strip245Cell45]⟩,
    ⟨⟨(983/3360), (41/140)⟩, [strip245Cell39, strip245Cell41, strip245Cell44, strip245Cell46]⟩]⟩

theorem strip245Box7_checked : strip245Box7.check 15 = true := by decide +kernel

def strip245Box8 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (3473/20000), (3567/4000), (36687/100000), (33827/50000), (3473/20000), (11557/100000), (15361/12000), ⟨(2272648357/5000000000), (2338100209/5000000000)⟩, ⟨(-14405035387649/62500000000000), (-22528763162941/250000000000000)⟩⟩,
   [⟨⟨(7/24), (491/1680)⟩, [strip245Cell47, strip245Cell49, strip245Cell50]⟩,
    ⟨⟨(491/1680), (41/140)⟩, [strip245Cell48, strip245Cell49, strip245Cell50]⟩]⟩

theorem strip245Box8_checked : strip245Box8.check 15 = true := by decide +kernel

def strip245Box9 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (1303/6250), (87603/100000), (41967/100000), (9309/12500), (1303/6250), (2683/20000), (12961/9600), ⟨(2272648357/5000000000), (293810169/625000000)⟩, ⟨(-1810164451209/7812500000000), (-22528763162941/250000000000000)⟩⟩,
   [⟨⟨(7/24), (491/1680)⟩, [strip245Cell51, strip245Cell53, strip245Cell54]⟩,
    ⟨⟨(491/1680), (41/140)⟩, [strip245Cell52, strip245Cell53, strip245Cell54]⟩]⟩

theorem strip245Box9_checked : strip245Box9.check 15 = true := by decide +kernel

def strip245Box10 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-19827/100000), (39097/100000)⟩, (10323/50000), (87633/100000), (42511/100000), (2969/4000), (10323/50000), (13333/100000), (15361/12000), ⟨(2272648357/5000000000), (939906031/2000000000)⟩, ⟨(-18635516876637/200000000000000), (36747506094007/200000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell55, strip245Cell56]⟩]⟩

theorem strip245Box10_checked : strip245Box10.check 15 = true := by decide +kernel

def strip245Box11 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(4887/12500), (156941/100000)⟩, (463/2000), (85449/100000), (55587/100000), (5187/6250), (463/2000), (102/625), (58118458970442365088082630592713030905243601232625725463749/45654459613259784725532383202057804748906167005600000000000), ⟨(2272648357/5000000000), (4717257361/10000000000)⟩, ⟨(11106432520659/62500000000000), (740331087492701/1000000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell57, strip245Cell58, strip245Cell59]⟩]⟩

theorem strip245Box11_checked : strip245Box11.check 15 = true := by decide +kernel

def strip245Box12 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(4887/12500), (29937/20000)⟩, (18511/100000), (1773/2000), (49651/100000), (75587/100000), (18511/100000), (2493/20000), (3707735747928730157302827797170710105403469850302893530023971/2908027525480973149391836355467845039517988201201400000000000), ⟨(2272648357/5000000000), (58554529/125000000)⟩, ⟨(11106432520659/62500000000000), (1752946934673/2500000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell60, strip245Cell61]⟩]⟩

theorem strip245Box12_checked : strip245Box12.check 15 = true := by decide +kernel

def strip245Box13 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(4887/12500), (13969/10000)⟩, (3443/20000), (89641/100000), (8441/20000), (9249/12500), (3443/20000), (11173/100000), (15361/12000), ⟨(2272648357/5000000000), (4675131051/10000000000)⟩, ⟨(11106432520659/62500000000000), (65306905651419/100000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell62, strip245Cell63]⟩]⟩

theorem strip245Box13_checked : strip245Box13.check 15 = true := by decide +kernel

def strip245Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip245Box0, strip245Box0_checked⟩,
   ⟨strip245Box1, strip245Box1_checked⟩,
   ⟨strip245Box2, strip245Box2_checked⟩,
   ⟨strip245Box3, strip245Box3_checked⟩,
   ⟨strip245Box4, strip245Box4_checked⟩,
   ⟨strip245Box5, strip245Box5_checked⟩,
   ⟨strip245Box6, strip245Box6_checked⟩,
   ⟨strip245Box7, strip245Box7_checked⟩,
   ⟨strip245Box8, strip245Box8_checked⟩,
   ⟨strip245Box9, strip245Box9_checked⟩,
   ⟨strip245Box10, strip245Box10_checked⟩,
   ⟨strip245Box11, strip245Box11_checked⟩,
   ⟨strip245Box12, strip245Box12_checked⟩,
   ⟨strip245Box13, strip245Box13_checked⟩]

end Sharp.Step15.CountPlacement
