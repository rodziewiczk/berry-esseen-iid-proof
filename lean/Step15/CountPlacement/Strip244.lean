module

public import Step15.Cover.Strip244

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 0 (by decide +kernel)⟩

def strip244Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(290774630974399/1000000000000000), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 1 (by decide +kernel)⟩

def strip244Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 2 (by decide +kernel)⟩

def strip244Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(290774630974399/1000000000000000), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 3 (by decide +kernel)⟩

def strip244Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/2), (-3/8)⟩, strip244From0.certified 4 (by decide +kernel)⟩

def strip244Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(61/210), (7/24)⟩, ⟨(-3/8), (-1/4)⟩, strip244From0.certified 5 (by decide +kernel)⟩

def strip244Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/4), 0⟩, strip244From0.certified 6 (by decide +kernel)⟩

def strip244Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(290774630974399/1000000000000000), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 7 (by decide +kernel)⟩

def strip244Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(61/210), (546456978563039/1875000000000000)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 8 (by decide +kernel)⟩

def strip244Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 9 (by decide +kernel)⟩

def strip244Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(61/210), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From0.certified 10 (by decide +kernel)⟩

def strip244Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From0.certified 11 (by decide +kernel)⟩

def strip244Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From0.certified 12 (by decide +kernel)⟩

def strip244Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 13 (by decide +kernel)⟩

def strip244Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(61/210), (54683692317569/187500000000000)⟩, ⟨(-1/4), 0⟩, strip244From0.certified 14 (by decide +kernel)⟩

def strip244Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/16)⟩, strip244From0.certified 15 (by decide +kernel)⟩

def strip244Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(61/210), (163/560)⟩, ⟨(1/16), (1/8)⟩, strip244From16.certified 0 (by decide +kernel)⟩

def strip244Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(163/560), (7/24)⟩, ⟨(1/16), (1/8)⟩, strip244From16.certified 1 (by decide +kernel)⟩

def strip244Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(61/210), (977/3360)⟩, ⟨(1/8), (5/32)⟩, strip244From16.certified 2 (by decide +kernel)⟩

def strip244Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(977/3360), (163/560)⟩, ⟨(1/8), (5/32)⟩, strip244From16.certified 3 (by decide +kernel)⟩

def strip244Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(61/210), (163/560)⟩, ⟨(-27/32), (-13/16)⟩, strip244From16.certified 4 (by decide +kernel)⟩

def strip244Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(163/560), (979/3360)⟩, ⟨(1/8), (5/32)⟩, strip244From16.certified 5 (by decide +kernel)⟩

def strip244Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(979/3360), (7/24)⟩, ⟨(1/8), (5/32)⟩, strip244From16.certified 6 (by decide +kernel)⟩

def strip244Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(163/560), (7/24)⟩, ⟨(-27/32), (-13/16)⟩, strip244From16.certified 7 (by decide +kernel)⟩

def strip244Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From16.certified 8 (by decide +kernel)⟩

def strip244Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From16.certified 9 (by decide +kernel)⟩

def strip244Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From16.certified 10 (by decide +kernel)⟩

def strip244Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(61/210), (546571791236489/1875000000000000)⟩, ⟨(-1/2), 0⟩, strip244From16.certified 11 (by decide +kernel)⟩

def strip244Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/16)⟩, strip244From16.certified 12 (by decide +kernel)⟩

def strip244Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(61/210), (163/560)⟩, ⟨(1/16), (1/8)⟩, strip244From16.certified 13 (by decide +kernel)⟩

def strip244Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(163/560), (7/24)⟩, ⟨(1/16), (1/8)⟩, strip244From16.certified 14 (by decide +kernel)⟩

def strip244Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(61/210), (163/560)⟩, ⟨(1/8), (3/16)⟩, strip244From16.certified 15 (by decide +kernel)⟩

def strip244Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(163/560), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From32.certified 0 (by decide +kernel)⟩

def strip244Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From32.certified 1 (by decide +kernel)⟩

def strip244Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From32.certified 2 (by decide +kernel)⟩

def strip244Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From32.certified 3 (by decide +kernel)⟩

def strip244Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(61/210), (136693397416469/468750000000000)⟩, ⟨(-1/4), 0⟩, strip244From32.certified 4 (by decide +kernel)⟩

def strip244Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/16)⟩, strip244From32.certified 5 (by decide +kernel)⟩

def strip244Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(61/210), (163/560)⟩, ⟨(1/16), (1/8)⟩, strip244From32.certified 6 (by decide +kernel)⟩

def strip244Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(163/560), (7/24)⟩, ⟨(1/16), (1/8)⟩, strip244From32.certified 7 (by decide +kernel)⟩

def strip244Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(61/210), (163/560)⟩, ⟨(1/8), (3/16)⟩, strip244From32.certified 8 (by decide +kernel)⟩

def strip244Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(163/560), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From32.certified 9 (by decide +kernel)⟩

def strip244Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(61/210), (68111521861109/234375000000000)⟩, ⟨0, (1/8)⟩, strip244From32.certified 10 (by decide +kernel)⟩

def strip244Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(61/210), (163/560)⟩, ⟨(1/8), (3/16)⟩, strip244From32.certified 11 (by decide +kernel)⟩

def strip244Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(163/560), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From32.certified 12 (by decide +kernel)⟩

def strip244Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From32.certified 13 (by decide +kernel)⟩

def strip244Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From32.certified 14 (by decide +kernel)⟩

def strip244Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(61/210), (4360361525363981/15000000000000000)⟩, ⟨0, (1/8)⟩, strip244From32.certified 15 (by decide +kernel)⟩

def strip244Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(61/210), (163/560)⟩, ⟨(1/8), (3/16)⟩, strip244From48.certified 0 (by decide +kernel)⟩

def strip244Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(163/560), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From48.certified 1 (by decide +kernel)⟩

def strip244Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From48.certified 2 (by decide +kernel)⟩

def strip244Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From48.certified 3 (by decide +kernel)⟩

def strip244Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From48.certified 4 (by decide +kernel)⟩

def strip244Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From48.certified 5 (by decide +kernel)⟩

def strip244Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), (-3/8)⟩, strip244From48.certified 6 (by decide +kernel)⟩

def strip244Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/8), (-5/16)⟩, strip244From48.certified 7 (by decide +kernel)⟩

def strip244Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(61/210), (163/560)⟩, ⟨(-5/16), (-1/4)⟩, strip244From48.certified 8 (by decide +kernel)⟩

def strip244Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(163/560), (7/24)⟩, ⟨(-5/16), (-1/4)⟩, strip244From48.certified 9 (by decide +kernel)⟩

def strip244Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(61/210), (977/3360)⟩, ⟨(-1/4), (-7/32)⟩, strip244From48.certified 10 (by decide +kernel)⟩

def strip244Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(977/3360), (163/560)⟩, ⟨(-1/4), (-7/32)⟩, strip244From48.certified 11 (by decide +kernel)⟩

def strip244Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(61/210), (977/3360)⟩, ⟨(-7/32), (-3/16)⟩, strip244From48.certified 12 (by decide +kernel)⟩

def strip244Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(977/3360), (163/560)⟩, ⟨(-7/32), (-3/16)⟩, strip244From48.certified 13 (by decide +kernel)⟩

def strip244Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(163/560), (979/3360)⟩, ⟨(-1/4), (-7/32)⟩, strip244From48.certified 14 (by decide +kernel)⟩

def strip244Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(979/3360), (7/24)⟩, ⟨(-1/4), (-7/32)⟩, strip244From48.certified 15 (by decide +kernel)⟩

def strip244Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(163/560), (979/3360)⟩, ⟨(-7/32), (-3/16)⟩, strip244From64.certified 0 (by decide +kernel)⟩

def strip244Cell65 : CountRectangle :=
  ⟨65, 5, ⟨(979/3360), (7/24)⟩, ⟨(-7/32), (-3/16)⟩, strip244From64.certified 1 (by decide +kernel)⟩

def strip244Cell66 : CountRectangle :=
  ⟨66, 5, ⟨(61/210), (977/3360)⟩, ⟨(-3/16), (-5/32)⟩, strip244From64.certified 2 (by decide +kernel)⟩

def strip244Cell67 : CountRectangle :=
  ⟨67, 5, ⟨(977/3360), (163/560)⟩, ⟨(-3/16), (-5/32)⟩, strip244From64.certified 3 (by decide +kernel)⟩

def strip244Cell68 : CountRectangle :=
  ⟨68, 5, ⟨(61/210), (163/560)⟩, ⟨(-5/32), (-1/8)⟩, strip244From64.certified 4 (by decide +kernel)⟩

def strip244Cell69 : CountRectangle :=
  ⟨69, 5, ⟨(163/560), (979/3360)⟩, ⟨(-3/16), (-5/32)⟩, strip244From64.certified 5 (by decide +kernel)⟩

def strip244Cell70 : CountRectangle :=
  ⟨70, 5, ⟨(979/3360), (7/24)⟩, ⟨(-3/16), (-5/32)⟩, strip244From64.certified 6 (by decide +kernel)⟩

def strip244Cell71 : CountRectangle :=
  ⟨71, 5, ⟨(163/560), (7/24)⟩, ⟨(-5/32), (-1/8)⟩, strip244From64.certified 7 (by decide +kernel)⟩

def strip244Cell72 : CountRectangle :=
  ⟨72, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/8), 0⟩, strip244From64.certified 8 (by decide +kernel)⟩

def strip244Cell73 : CountRectangle :=
  ⟨73, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/2)⟩, strip244From64.certified 9 (by decide +kernel)⟩

def strip244Box0 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-84313/50000), (-15931/20000)⟩, (19567/100000), (87953/100000), (6429/12500), (78749/100000), (19567/100000), (1677/12500), (24350288499610859112247904704180793993217964182931676284607/19044101394032016514353993743134602273338620026080000000000), ⟨(4539821287/10000000000), (585824591/1250000000)⟩, ⟨(-49392628740983/62500000000000), (-72323892923197/200000000000000)⟩⟩,
   [⟨⟨(61/210), (290774630974399/1000000000000000)⟩, [strip244Cell0]⟩,
    ⟨⟨(290774630974399/1000000000000000), (7/24)⟩, [strip244Cell0, strip244Cell1]⟩]⟩

theorem strip244Box0_checked : strip244Box0.check 15 = true := by decide +kernel

def strip244Box1 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-161367/100000), (-15931/20000)⟩, (17273/100000), (22369/25000), (969/2000), (74687/100000), (17273/100000), (5753/50000), (20517494236568408677715225935616181318503755134331220961179/16041363122288373744610517090875993926692821478160000000000), ⟨(4539821287/10000000000), (2335126097/5000000000)⟩, ⟨(-376812292894599/500000000000000), (-72323892923197/200000000000000)⟩⟩,
   [⟨⟨(61/210), (290774630974399/1000000000000000)⟩, [strip244Cell2]⟩,
    ⟨⟨(290774630974399/1000000000000000), (7/24)⟩, [strip244Cell2, strip244Cell3]⟩]⟩

theorem strip244Box1_checked : strip244Box1.check 15 = true := by decide +kernel

def strip244Box2 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-34409/20000), (-15931/20000)⟩, (21757/100000), (4361/5000), (11533/25000), (2489/3125), (21757/100000), (859/6250), (15361/12000), ⟨(4539821287/10000000000), (73471051/156250000)⟩, ⟨(-2528065393859/3125000000000), (-72323892923197/200000000000000)⟩⟩,
   [⟨⟨(61/210), (290774630974399/1000000000000000)⟩, [strip244Cell4, strip244Cell5, strip244Cell6]⟩,
    ⟨⟨(290774630974399/1000000000000000), (7/24)⟩, [strip244Cell4, strip244Cell5, strip244Cell6, strip244Cell7]⟩]⟩

theorem strip244Box2_checked : strip244Box2.check 15 = true := by decide +kernel

def strip244Box3 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-9957/12500), (9623/25000)⟩, (4161/25000), (89687/100000), (43129/100000), (67781/100000), (4161/25000), (11117/100000), (84594241225850806626344106051059967525481340328196696482133/66054682138954795568277058618715158027823588776320000000000), ⟨(4539821287/10000000000), (4665760627/10000000000)⟩, ⟨(-46456978563039/125000000000000), (44898614513621/250000000000000)⟩⟩,
   [⟨⟨(61/210), (546456978563039/1875000000000000)⟩, [strip244Cell8, strip244Cell9, strip244Cell10, strip244Cell11, strip244Cell12, strip244Cell13]⟩,
    ⟨⟨(546456978563039/1875000000000000), (7/24)⟩, [strip244Cell9, strip244Cell10, strip244Cell11, strip244Cell12, strip244Cell13]⟩]⟩

theorem strip244Box3_checked : strip244Box3.check 15 = true := by decide +kernel

def strip244Box4 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-9957/12500), (9623/25000)⟩, (22007/100000), (86807/100000), (12971/25000), (78547/100000), (22007/100000), (3699/25000), (12961/9600), ⟨(4539821287/10000000000), (470391917/1000000000)⟩, ⟨(-4683692317569/12500000000000), (4526581417291/25000000000000)⟩⟩,
   [⟨⟨(61/210), (977/3360)⟩, [strip244Cell14, strip244Cell15, strip244Cell16, strip244Cell18, strip244Cell20, strip244Cell24, strip244Cell25, strip244Cell26]⟩,
    ⟨⟨(977/3360), (163/560)⟩, [strip244Cell14, strip244Cell15, strip244Cell16, strip244Cell19, strip244Cell20, strip244Cell24, strip244Cell25, strip244Cell26]⟩,
    ⟨⟨(163/560), (979/3360)⟩, [strip244Cell14, strip244Cell15, strip244Cell17, strip244Cell21, strip244Cell23, strip244Cell24, strip244Cell25, strip244Cell26]⟩,
    ⟨⟨(979/3360), (54683692317569/187500000000000)⟩, [strip244Cell14, strip244Cell15, strip244Cell17, strip244Cell22, strip244Cell23, strip244Cell24, strip244Cell25, strip244Cell26]⟩,
    ⟨⟨(54683692317569/187500000000000), (7/24)⟩, [strip244Cell15, strip244Cell17, strip244Cell22, strip244Cell23, strip244Cell24, strip244Cell25, strip244Cell26]⟩]⟩

theorem strip244Box4_checked : strip244Box4.check 15 = true := by decide +kernel

def strip244Box5 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-9957/12500), (9623/25000)⟩, (913/5000), (71/80), (23137/50000), (17691/25000), (913/5000), (6067/50000), (1246573018018728481058348782977151726057358766856427162055943/975190574440068062182246696413327981156695751307920000000000), ⟨(4539821287/10000000000), (4677291477/10000000000)⟩, ⟨(-46571791236489/125000000000000), (45009575883171/250000000000000)⟩⟩,
   [⟨⟨(61/210), (163/560)⟩, [strip244Cell27, strip244Cell28, strip244Cell29, strip244Cell31, strip244Cell33, strip244Cell34, strip244Cell35]⟩,
    ⟨⟨(163/560), (546571791236489/1875000000000000)⟩, [strip244Cell27, strip244Cell28, strip244Cell30, strip244Cell32, strip244Cell33, strip244Cell34, strip244Cell35]⟩,
    ⟨⟨(546571791236489/1875000000000000), (7/24)⟩, [strip244Cell28, strip244Cell30, strip244Cell32, strip244Cell33, strip244Cell34, strip244Cell35]⟩]⟩

theorem strip244Box5_checked : strip244Box5.check 15 = true := by decide +kernel

def strip244Box6 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-9957/12500), (-25059/50000)⟩, (2111/10000), (43697/50000), (2689/6250), (4691/6250), (2111/10000), (2717/20000), (15361/12000), ⟨(4539821287/10000000000), (1174389617/2500000000)⟩, ⟨(-11693397416469/31250000000000), (-113763381630933/500000000000000)⟩⟩,
   [⟨⟨(61/210), (163/560)⟩, [strip244Cell36, strip244Cell37, strip244Cell38, strip244Cell40]⟩,
    ⟨⟨(163/560), (136693397416469/468750000000000)⟩, [strip244Cell36, strip244Cell37, strip244Cell39, strip244Cell41]⟩,
    ⟨⟨(136693397416469/468750000000000), (7/24)⟩, [strip244Cell37, strip244Cell39, strip244Cell41]⟩]⟩

theorem strip244Box6_checked : strip244Box6.check 15 = true := by decide +kernel

def strip244Box7 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-50119/100000), (-10291/50000)⟩, (8733/50000), (89141/100000), (18371/50000), (67483/100000), (8733/50000), (719/6250), (15361/12000), ⟨(4539821287/10000000000), (72994211/156250000)⟩, ⟨(-3658396861109/15625000000000), (-46719300864517/500000000000000)⟩⟩,
   [⟨⟨(61/210), (68111521861109/234375000000000)⟩, [strip244Cell42, strip244Cell43, strip244Cell45, strip244Cell46]⟩,
    ⟨⟨(68111521861109/234375000000000), (163/560)⟩, [strip244Cell43, strip244Cell45, strip244Cell46]⟩,
    ⟨⟨(163/560), (7/24)⟩, [strip244Cell44, strip244Cell45, strip244Cell46]⟩]⟩

theorem strip244Box7_checked : strip244Box7.check 15 = true := by decide +kernel

def strip244Box8 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-50119/100000), (-10291/50000)⟩, (10449/50000), (87533/100000), (10503/25000), (18593/25000), (10449/50000), (671/5000), (12961/9600), ⟨(4539821287/10000000000), (4696053899/10000000000)⟩, ⟨(-235361525363981/1000000000000000), (-46719300864517/500000000000000)⟩⟩,
   [⟨⟨(61/210), (4360361525363981/15000000000000000)⟩, [strip244Cell47, strip244Cell48, strip244Cell50, strip244Cell51]⟩,
    ⟨⟨(4360361525363981/15000000000000000), (163/560)⟩, [strip244Cell48, strip244Cell50, strip244Cell51]⟩,
    ⟨⟨(163/560), (7/24)⟩, [strip244Cell49, strip244Cell50, strip244Cell51]⟩]⟩

theorem strip244Box8_checked : strip244Box8.check 15 = true := by decide +kernel

def strip244Box9 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-20583/100000), (9623/25000)⟩, (10337/50000), (87623/100000), (10617/25000), (14807/20000), (10337/50000), (1329/10000), (15361/12000), ⟨(4539821287/10000000000), (4694463643/10000000000)⟩, ⟨(-96626145163869/1000000000000000), (45174823636589/250000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell52, strip244Cell53]⟩]⟩

theorem strip244Box9_checked : strip244Box9.check 15 = true := by decide +kernel

def strip244Box10 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(38491/100000), (156639/100000)⟩, (29047/100000), (40773/50000), (61323/100000), (89301/100000), (29047/100000), (19591/100000), (264727401933830247492752731643222505319386709673/209972245150321689851967368698301991895000000000), ⟨(4539821287/10000000000), (4753544877/10000000000)⟩, ⟨(174742261157917/1000000000000000), (744590515988403/1000000000000000)⟩⟩,
   [⟨⟨(61/210), (977/3360)⟩, [strip244Cell54, strip244Cell55, strip244Cell56, strip244Cell58, strip244Cell60, strip244Cell66, strip244Cell68, strip244Cell72, strip244Cell73]⟩,
    ⟨⟨(977/3360), (163/560)⟩, [strip244Cell54, strip244Cell55, strip244Cell56, strip244Cell59, strip244Cell61, strip244Cell67, strip244Cell68, strip244Cell72, strip244Cell73]⟩,
    ⟨⟨(163/560), (979/3360)⟩, [strip244Cell54, strip244Cell55, strip244Cell57, strip244Cell62, strip244Cell64, strip244Cell69, strip244Cell71, strip244Cell72, strip244Cell73]⟩,
    ⟨⟨(979/3360), (7/24)⟩, [strip244Cell54, strip244Cell55, strip244Cell57, strip244Cell63, strip244Cell65, strip244Cell70, strip244Cell71, strip244Cell72, strip244Cell73]⟩]⟩

theorem strip244Box10_checked : strip244Box10.check 15 = true := by decide +kernel

def strip244Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip244Box0, strip244Box0_checked⟩,
   ⟨strip244Box1, strip244Box1_checked⟩,
   ⟨strip244Box2, strip244Box2_checked⟩,
   ⟨strip244Box3, strip244Box3_checked⟩,
   ⟨strip244Box4, strip244Box4_checked⟩,
   ⟨strip244Box5, strip244Box5_checked⟩,
   ⟨strip244Box6, strip244Box6_checked⟩,
   ⟨strip244Box7, strip244Box7_checked⟩,
   ⟨strip244Box8, strip244Box8_checked⟩,
   ⟨strip244Box9, strip244Box9_checked⟩,
   ⟨strip244Box10, strip244Box10_checked⟩]

end Sharp.Step15.CountPlacement
