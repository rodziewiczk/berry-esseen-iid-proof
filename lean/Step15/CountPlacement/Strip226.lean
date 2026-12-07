module

public import Step15.Cover.Strip226

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(113/420), (6326106531671/23437500000000)⟩, ⟨(-25/32), (-3/4)⟩, strip226From0.certified 0 (by decide +kernel)⟩

def strip226Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From0.certified 1 (by decide +kernel)⟩

def strip226Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-3/8)⟩, strip226From0.certified 2 (by decide +kernel)⟩

def strip226Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(113/420), (227/840)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 3 (by decide +kernel)⟩

def strip226Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(4045646578780889/15000000000000000), (227/840)⟩, ⟨(-5/16), (-1/4)⟩, strip226From0.certified 4 (by decide +kernel)⟩

def strip226Cell5 : CountRectangle :=
  ⟨5, 3, ⟨(113/420), (808289428755197/3000000000000000)⟩, ⟨0, (1/4)⟩, strip226From0.certified 5 (by decide +kernel)⟩

def strip226Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From0.certified 6 (by decide +kernel)⟩

def strip226Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-1/4)⟩, strip226From0.certified 7 (by decide +kernel)⟩

def strip226Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(113/420), (151/560)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 8 (by decide +kernel)⟩

def strip226Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(151/560), (227/840)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 9 (by decide +kernel)⟩

def strip226Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(113/420), (151/560)⟩, ⟨(-5/16), (-1/4)⟩, strip226From0.certified 10 (by decide +kernel)⟩

def strip226Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(151/560), (227/840)⟩, ⟨(-5/16), (-1/4)⟩, strip226From0.certified 11 (by decide +kernel)⟩

def strip226Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From0.certified 12 (by decide +kernel)⟩

def strip226Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From0.certified 13 (by decide +kernel)⟩

def strip226Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(113/420), (151/560)⟩, ⟨(1/8), (5/32)⟩, strip226From0.certified 14 (by decide +kernel)⟩

def strip226Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(113/420), (181/672)⟩, ⟨(5/32), (3/16)⟩, strip226From0.certified 15 (by decide +kernel)⟩

def strip226Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(181/672), (151/560)⟩, ⟨(5/32), (3/16)⟩, strip226From16.certified 0 (by decide +kernel)⟩

def strip226Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(151/560), (227/840)⟩, ⟨(1/8), (5/32)⟩, strip226From16.certified 1 (by decide +kernel)⟩

def strip226Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(151/560), (907/3360)⟩, ⟨(5/32), (3/16)⟩, strip226From16.certified 2 (by decide +kernel)⟩

def strip226Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(907/3360), (227/840)⟩, ⟨(5/32), (11/64)⟩, strip226From16.certified 3 (by decide +kernel)⟩

def strip226Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(907/3360), (121/448)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 4 (by decide +kernel)⟩

def strip226Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(121/448), (227/840)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 5 (by decide +kernel)⟩

def strip226Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(113/420), (603/2240)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 6 (by decide +kernel)⟩

def strip226Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(603/2240), (181/672)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 7 (by decide +kernel)⟩

def strip226Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(113/420), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From16.certified 8 (by decide +kernel)⟩

def strip226Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(181/672), (1811/6720)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 9 (by decide +kernel)⟩

def strip226Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(1811/6720), (151/560)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 10 (by decide +kernel)⟩

def strip226Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From16.certified 11 (by decide +kernel)⟩

def strip226Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(269620203370131/1000000000000000), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From16.certified 12 (by decide +kernel)⟩

def strip226Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(151/560), (725/2688)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 13 (by decide +kernel)⟩

def strip226Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(725/2688), (259/960)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 14 (by decide +kernel)⟩

def strip226Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(259/960), (1209/4480)⟩, ⟨(3/16), (13/64)⟩, strip226From16.certified 15 (by decide +kernel)⟩

def strip226Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(1209/4480), (907/3360)⟩, ⟨(3/16), (13/64)⟩, strip226From32.certified 0 (by decide +kernel)⟩

def strip226Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(151/560), (907/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip226From32.certified 1 (by decide +kernel)⟩

def strip226Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(907/3360), (3629/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From32.certified 2 (by decide +kernel)⟩

def strip226Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(3629/13440), (121/448)⟩, ⟨(3/16), (13/64)⟩, strip226From32.certified 3 (by decide +kernel)⟩

def strip226Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(121/448), (3631/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From32.certified 4 (by decide +kernel)⟩

def strip226Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(3631/13440), (227/840)⟩, ⟨(3/16), (13/64)⟩, strip226From32.certified 5 (by decide +kernel)⟩

def strip226Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(907/3360), (227/840)⟩, ⟨(-51/64), (-25/32)⟩, strip226From32.certified 6 (by decide +kernel)⟩

def strip226Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From32.certified 7 (by decide +kernel)⟩

def strip226Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-1/4)⟩, strip226From32.certified 8 (by decide +kernel)⟩

def strip226Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From32.certified 9 (by decide +kernel)⟩

def strip226Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From32.certified 10 (by decide +kernel)⟩

def strip226Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(113/420), (227/840)⟩, ⟨(1/8), (3/16)⟩, strip226From32.certified 11 (by decide +kernel)⟩

def strip226Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(113/420), (227/840)⟩, ⟨(-13/16), (-3/4)⟩, strip226From32.certified 12 (by decide +kernel)⟩

def strip226Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(113/420), (227/840)⟩, ⟨(-3/8), (-5/16)⟩, strip226From32.certified 13 (by decide +kernel)⟩

def strip226Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(113/420), (227/840)⟩, ⟨(-5/16), (-1/4)⟩, strip226From32.certified 14 (by decide +kernel)⟩

def strip226Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From32.certified 15 (by decide +kernel)⟩

def strip226Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From48.certified 0 (by decide +kernel)⟩

def strip226Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(113/420), (227/840)⟩, ⟨(1/8), (3/16)⟩, strip226From48.certified 1 (by decide +kernel)⟩

def strip226Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(113/420), (151/560)⟩, ⟨(-13/16), (-3/4)⟩, strip226From48.certified 2 (by decide +kernel)⟩

def strip226Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(151/560), (907/3360)⟩, ⟨(3/16), (7/32)⟩, strip226From48.certified 3 (by decide +kernel)⟩

def strip226Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(907/3360), (227/840)⟩, ⟨(3/16), (7/32)⟩, strip226From48.certified 4 (by decide +kernel)⟩

def strip226Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From48.certified 5 (by decide +kernel)⟩

def strip226Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(113/420), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 6 (by decide +kernel)⟩

def strip226Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 7 (by decide +kernel)⟩

def strip226Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From48.certified 8 (by decide +kernel)⟩

def strip226Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(151/560), (675220718776609/2500000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 9 (by decide +kernel)⟩

def strip226Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From48.certified 10 (by decide +kernel)⟩

def strip226Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From48.certified 11 (by decide +kernel)⟩

def strip226Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From48.certified 12 (by decide +kernel)⟩

def strip226Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(113/420), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 13 (by decide +kernel)⟩

def strip226Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 14 (by decide +kernel)⟩

def strip226Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From48.certified 15 (by decide +kernel)⟩

def strip226Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(151/560), (675220718776609/2500000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip226From64.certified 0 (by decide +kernel)⟩

def strip226Cell65 : CountRectangle :=
  ⟨65, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From64.certified 1 (by decide +kernel)⟩

def strip226Cell66 : CountRectangle :=
  ⟨66, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From64.certified 2 (by decide +kernel)⟩

def strip226Cell67 : CountRectangle :=
  ⟨67, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From64.certified 3 (by decide +kernel)⟩

def strip226Box0 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-8663/5000), (-80761/100000)⟩, (22951/100000), (43081/50000), (14163/25000), (84827/100000), (22951/100000), (14451/100000), (127963085161243118822604693487823198118852041269/96080470564095116278882267204745074540625000000), ⟨(4434647649/10000000000), (144058817/312500000)⟩, ⟨(-1247981531671/1562500000000), (-358146578780889/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (4045646578780889/15000000000000000)⟩, [strip226Cell0, strip226Cell1, strip226Cell2, strip226Cell3]⟩,
    ⟨⟨(4045646578780889/15000000000000000), (6326106531671/23437500000000)⟩, [strip226Cell0, strip226Cell1, strip226Cell2, strip226Cell3, strip226Cell4]⟩,
    ⟨⟨(6326106531671/23437500000000), (227/840)⟩, [strip226Cell1, strip226Cell2, strip226Cell3, strip226Cell4]⟩]⟩

theorem strip226Box0_checked : strip226Box0.check 15 = true := by decide +kernel

def strip226Box1 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-34409/20000), (-80761/100000)⟩, (10809/50000), (43613/50000), (13361/25000), (10119/12500), (10809/50000), (6439/50000), (168406372463072361933854273971870150682266075709296051227447557/126749709973821048237136579717508994598157288625202575000000000), ⟨(4434647649/10000000000), (4600233333/10000000000)⟩, ⟨(-158289428755197/200000000000000), (-358146578780889/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (808289428755197/3000000000000000)⟩, [strip226Cell5, strip226Cell6, strip226Cell7]⟩,
    ⟨⟨(808289428755197/3000000000000000), (227/840)⟩, [strip226Cell6, strip226Cell7]⟩]⟩

theorem strip226Box1_checked : strip226Box1.check 15 = true := by decide +kernel

def strip226Box2 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (24421/100000), (17027/20000), (56287/100000), (41053/50000), (24421/100000), (15409/100000), (3812763994188473149638035493218511593040884959733/2867291885131684823146403321549330497518750000000), ⟨(4434647649/10000000000), (4620499257/10000000000)⟩, ⟨(-186580380496917/500000000000000), (34889389889607/200000000000000)⟩⟩,
   [⟨⟨(113/420), (603/2240)⟩, [strip226Cell8, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14, strip226Cell15, strip226Cell22, strip226Cell24]⟩,
    ⟨⟨(603/2240), (181/672)⟩, [strip226Cell8, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14, strip226Cell15, strip226Cell23, strip226Cell24]⟩,
    ⟨⟨(181/672), (1811/6720)⟩, [strip226Cell8, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14, strip226Cell16, strip226Cell25, strip226Cell27]⟩,
    ⟨⟨(1811/6720), (269620203370131/1000000000000000)⟩, [strip226Cell8, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14, strip226Cell16, strip226Cell26, strip226Cell27]⟩,
    ⟨⟨(269620203370131/1000000000000000), (151/560)⟩, [strip226Cell8, strip226Cell10, strip226Cell12, strip226Cell13, strip226Cell14, strip226Cell16, strip226Cell26, strip226Cell27, strip226Cell28]⟩,
    ⟨⟨(151/560), (725/2688)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell18, strip226Cell29, strip226Cell33, strip226Cell39]⟩,
    ⟨⟨(725/2688), (259/960)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell33, strip226Cell39]⟩,
    ⟨⟨(259/960), (1209/4480)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell18, strip226Cell31, strip226Cell33, strip226Cell39]⟩,
    ⟨⟨(1209/4480), (907/3360)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell18, strip226Cell32, strip226Cell33, strip226Cell39]⟩,
    ⟨⟨(907/3360), (3629/13440)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell19, strip226Cell20, strip226Cell34, strip226Cell38, strip226Cell39]⟩,
    ⟨⟨(3629/13440), (121/448)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell19, strip226Cell20, strip226Cell35, strip226Cell38, strip226Cell39]⟩,
    ⟨⟨(121/448), (3631/13440)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell19, strip226Cell21, strip226Cell36, strip226Cell38, strip226Cell39]⟩,
    ⟨⟨(3631/13440), (227/840)⟩, [strip226Cell9, strip226Cell11, strip226Cell12, strip226Cell13, strip226Cell17, strip226Cell19, strip226Cell21, strip226Cell37, strip226Cell38, strip226Cell39]⟩]⟩

theorem strip226Box2_checked : strip226Box2.check 15 = true := by decide +kernel

def strip226Box3 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (21727/100000), (86997/100000), (52611/100000), (38727/50000), (21727/100000), (13337/100000), (388925374418009946494783774541308339723331362405369853550911077/291713752882024021444091340361118127492827314782094575000000000), ⟨(4434647649/10000000000), (115025577/250000000)⟩, ⟨(-4644847824837/12500000000000), (868558131927/5000000000000)⟩⟩,
   [⟨⟨(113/420), (227/840)⟩, [strip226Cell40, strip226Cell41, strip226Cell42, strip226Cell43, strip226Cell44]⟩]⟩

theorem strip226Box3_checked : strip226Box3.check 15 = true := by decide +kernel

def strip226Box4 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (11833/50000), (17293/20000), (22863/50000), (78727/100000), (11833/50000), (689/5000), (12961/9600), ⟨(4434647649/10000000000), (4615049301/10000000000)⟩, ⟨(-186360305823681/500000000000000), (34848237271851/200000000000000)⟩⟩,
   [⟨⟨(113/420), (151/560)⟩, [strip226Cell45, strip226Cell46, strip226Cell47, strip226Cell48, strip226Cell49, strip226Cell50]⟩,
    ⟨⟨(151/560), (907/3360)⟩, [strip226Cell45, strip226Cell46, strip226Cell47, strip226Cell48, strip226Cell49, strip226Cell51, strip226Cell53]⟩,
    ⟨⟨(907/3360), (227/840)⟩, [strip226Cell45, strip226Cell46, strip226Cell47, strip226Cell48, strip226Cell49, strip226Cell52, strip226Cell53]⟩]⟩

theorem strip226Box4_checked : strip226Box4.check 15 = true := by decide +kernel

def strip226Box5 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (24421/100000), (17027/20000), (571/1000), (42321/50000), (24421/100000), (15493/100000), (3812763994188473149638035493218511593040884959733/2867291885131684823146403321549330497518750000000), ⟨(4434647649/10000000000), (4620499257/10000000000)⟩, ⟨(83712843670173/500000000000000), (72204541889139/100000000000000)⟩⟩,
   [⟨⟨(113/420), (181/672)⟩, [strip226Cell54, strip226Cell56, strip226Cell59, strip226Cell60]⟩,
    ⟨⟨(181/672), (151/560)⟩, [strip226Cell55, strip226Cell56, strip226Cell59, strip226Cell60]⟩,
    ⟨⟨(151/560), (675220718776609/2500000000000000)⟩, [strip226Cell57, strip226Cell58, strip226Cell59, strip226Cell60]⟩,
    ⟨⟨(675220718776609/2500000000000000), (227/840)⟩, [strip226Cell58, strip226Cell59, strip226Cell60]⟩]⟩

theorem strip226Box5_checked : strip226Box5.check 15 = true := by decide +kernel

def strip226Box6 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (24709/100000), (17021/20000), (54749/100000), (81437/100000), (24709/100000), (14949/100000), (158700889237973251493222051527244047255687074413/119901333960396104967387893524841822620312500000), ⟨(4434647649/10000000000), (577822061/1250000000)⟩, ⟨(83712843670173/500000000000000), (9029625347247/12500000000000)⟩⟩,
   [⟨⟨(113/420), (181/672)⟩, [strip226Cell61, strip226Cell63, strip226Cell66, strip226Cell67]⟩,
    ⟨⟨(181/672), (151/560)⟩, [strip226Cell62, strip226Cell63, strip226Cell66, strip226Cell67]⟩,
    ⟨⟨(151/560), (675220718776609/2500000000000000)⟩, [strip226Cell64, strip226Cell65, strip226Cell66, strip226Cell67]⟩,
    ⟨⟨(675220718776609/2500000000000000), (227/840)⟩, [strip226Cell65, strip226Cell66, strip226Cell67]⟩]⟩

theorem strip226Box6_checked : strip226Box6.check 15 = true := by decide +kernel

def strip226Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip226Box0, strip226Box0_checked⟩,
   ⟨strip226Box1, strip226Box1_checked⟩,
   ⟨strip226Box2, strip226Box2_checked⟩,
   ⟨strip226Box3, strip226Box3_checked⟩,
   ⟨strip226Box4, strip226Box4_checked⟩,
   ⟨strip226Box5, strip226Box5_checked⟩,
   ⟨strip226Box6, strip226Box6_checked⟩]

end Sharp.Step15.CountPlacement
