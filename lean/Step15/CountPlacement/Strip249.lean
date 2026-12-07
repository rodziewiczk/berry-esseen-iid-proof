module

public import Step15.Cover.Strip249

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip249Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 0 (by decide +kernel)⟩

def strip249Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(83/280), (25/84)⟩, ⟨0, (1/16)⟩, strip249From0.certified 1 (by decide +kernel)⟩

def strip249Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/16), (1/8)⟩, strip249From0.certified 2 (by decide +kernel)⟩

def strip249Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/16), (1/8)⟩, strip249From0.certified 3 (by decide +kernel)⟩

def strip249Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(83/280), (25/84)⟩, ⟨(-3/8), (-5/16)⟩, strip249From0.certified 4 (by decide +kernel)⟩

def strip249Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(83/280), (25/84)⟩, ⟨(-5/16), (-1/4)⟩, strip249From0.certified 5 (by decide +kernel)⟩

def strip249Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(83/280), (25/84)⟩, ⟨(-1/4), 0⟩, strip249From0.certified 6 (by decide +kernel)⟩

def strip249Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(83/280), (25/84)⟩, ⟨0, (1/16)⟩, strip249From0.certified 7 (by decide +kernel)⟩

def strip249Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/16), (3/32)⟩, strip249From0.certified 8 (by decide +kernel)⟩

def strip249Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(139168066711409/468750000000000), (499/1680)⟩, ⟨(3/32), (7/64)⟩, strip249From0.certified 9 (by decide +kernel)⟩

def strip249Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/16), (3/32)⟩, strip249From0.certified 10 (by decide +kernel)⟩

def strip249Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(499/1680), (1997/6720)⟩, ⟨(3/32), (7/64)⟩, strip249From0.certified 11 (by decide +kernel)⟩

def strip249Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(1997/6720), (333/1120)⟩, ⟨(3/32), (7/64)⟩, strip249From0.certified 12 (by decide +kernel)⟩

def strip249Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(333/1120), (1999/6720)⟩, ⟨(3/32), (7/64)⟩, strip249From0.certified 13 (by decide +kernel)⟩

def strip249Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(1999/6720), (25/84)⟩, ⟨(3/32), (7/64)⟩, strip249From0.certified 14 (by decide +kernel)⟩

def strip249Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(83/280), (25/84)⟩, ⟨0, (1/8)⟩, strip249From0.certified 15 (by decide +kernel)⟩

def strip249Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/8), (3/16)⟩, strip249From16.certified 0 (by decide +kernel)⟩

def strip249Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/8), (3/16)⟩, strip249From16.certified 1 (by decide +kernel)⟩

def strip249Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(83/280), (25/84)⟩, ⟨(-13/16), (-3/4)⟩, strip249From16.certified 2 (by decide +kernel)⟩

def strip249Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From16.certified 3 (by decide +kernel)⟩

def strip249Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From16.certified 4 (by decide +kernel)⟩

def strip249Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/16), (3/32)⟩, strip249From16.certified 5 (by decide +kernel)⟩

def strip249Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(83/280), (997/3360)⟩, ⟨(3/32), (7/64)⟩, strip249From16.certified 6 (by decide +kernel)⟩

def strip249Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(83/280), (1993/6720)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 7 (by decide +kernel)⟩

def strip249Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(1993/6720), (997/3360)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 8 (by decide +kernel)⟩

def strip249Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(997/3360), (499/1680)⟩, ⟨(3/32), (7/64)⟩, strip249From16.certified 9 (by decide +kernel)⟩

def strip249Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(997/3360), (19/64)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 10 (by decide +kernel)⟩

def strip249Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(19/64), (499/1680)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 11 (by decide +kernel)⟩

def strip249Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/16), (3/32)⟩, strip249From16.certified 12 (by decide +kernel)⟩

def strip249Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(499/1680), (333/1120)⟩, ⟨(3/32), (7/64)⟩, strip249From16.certified 13 (by decide +kernel)⟩

def strip249Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(499/1680), (1997/6720)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 14 (by decide +kernel)⟩

def strip249Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(1997/6720), (333/1120)⟩, ⟨(7/64), (1/8)⟩, strip249From16.certified 15 (by decide +kernel)⟩

def strip249Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(333/1120), (25/84)⟩, ⟨(3/32), (1/8)⟩, strip249From32.certified 0 (by decide +kernel)⟩

def strip249Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(83/280), (1993/6720)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 1 (by decide +kernel)⟩

def strip249Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(1993/6720), (997/3360)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 2 (by decide +kernel)⟩

def strip249Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(83/280), (1993/6720)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 3 (by decide +kernel)⟩

def strip249Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(1993/6720), (997/3360)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 4 (by decide +kernel)⟩

def strip249Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(997/3360), (19/64)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 5 (by decide +kernel)⟩

def strip249Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(19/64), (499/1680)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 6 (by decide +kernel)⟩

def strip249Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(997/3360), (19/64)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 7 (by decide +kernel)⟩

def strip249Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(19/64), (499/1680)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 8 (by decide +kernel)⟩

def strip249Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(83/280), (499/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip249From32.certified 9 (by decide +kernel)⟩

def strip249Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(499/1680), (1997/6720)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 10 (by decide +kernel)⟩

def strip249Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(1997/6720), (333/1120)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 11 (by decide +kernel)⟩

def strip249Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(499/1680), (1997/6720)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 12 (by decide +kernel)⟩

def strip249Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(1997/6720), (333/1120)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 13 (by decide +kernel)⟩

def strip249Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(333/1120), (25/84)⟩, ⟨(1/8), (9/64)⟩, strip249From32.certified 14 (by decide +kernel)⟩

def strip249Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(333/1120), (1999/6720)⟩, ⟨(9/64), (5/32)⟩, strip249From32.certified 15 (by decide +kernel)⟩

def strip249Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(1999/6720), (25/84)⟩, ⟨(9/64), (5/32)⟩, strip249From48.certified 0 (by decide +kernel)⟩

def strip249Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(499/1680), (25/84)⟩, ⟨(-27/32), (-13/16)⟩, strip249From48.certified 1 (by decide +kernel)⟩

def strip249Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(83/280), (25/84)⟩, ⟨(-13/16), (-3/4)⟩, strip249From48.certified 2 (by decide +kernel)⟩

def strip249Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From48.certified 3 (by decide +kernel)⟩

def strip249Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From48.certified 4 (by decide +kernel)⟩

def strip249Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/16), (1/8)⟩, strip249From48.certified 5 (by decide +kernel)⟩

def strip249Cell54 : CountRectangle :=
  ⟨54, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/16), (1/8)⟩, strip249From48.certified 6 (by decide +kernel)⟩

def strip249Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/8), (3/16)⟩, strip249From48.certified 7 (by decide +kernel)⟩

def strip249Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/8), (3/16)⟩, strip249From48.certified 8 (by decide +kernel)⟩

def strip249Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(83/280), (25/84)⟩, ⟨(-13/16), (-3/4)⟩, strip249From48.certified 9 (by decide +kernel)⟩

def strip249Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From48.certified 10 (by decide +kernel)⟩

def strip249Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From48.certified 11 (by decide +kernel)⟩

def strip249Cell60 : CountRectangle :=
  ⟨60, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/16), (1/8)⟩, strip249From48.certified 12 (by decide +kernel)⟩

def strip249Cell61 : CountRectangle :=
  ⟨61, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/16), (1/8)⟩, strip249From48.certified 13 (by decide +kernel)⟩

def strip249Cell62 : CountRectangle :=
  ⟨62, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/8), (3/16)⟩, strip249From48.certified 14 (by decide +kernel)⟩

def strip249Cell63 : CountRectangle :=
  ⟨63, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/8), (3/16)⟩, strip249From48.certified 15 (by decide +kernel)⟩

def strip249Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(83/280), (499/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip249From64.certified 0 (by decide +kernel)⟩

def strip249Cell65 : CountRectangle :=
  ⟨65, 5, ⟨(499/1680), (25/84)⟩, ⟨(-13/16), (-3/4)⟩, strip249From64.certified 1 (by decide +kernel)⟩

def strip249Cell66 : CountRectangle :=
  ⟨66, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From64.certified 2 (by decide +kernel)⟩

def strip249Cell67 : CountRectangle :=
  ⟨67, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From64.certified 3 (by decide +kernel)⟩

def strip249Cell68 : CountRectangle :=
  ⟨68, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), (-1/4)⟩, strip249From64.certified 4 (by decide +kernel)⟩

def strip249Cell69 : CountRectangle :=
  ⟨69, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/4), 0⟩, strip249From64.certified 5 (by decide +kernel)⟩

def strip249Cell70 : CountRectangle :=
  ⟨70, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/2)⟩, strip249From64.certified 6 (by decide +kernel)⟩

def strip249Cell71 : CountRectangle :=
  ⟨71, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From64.certified 7 (by decide +kernel)⟩

def strip249Cell72 : CountRectangle :=
  ⟨72, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/2)⟩, strip249From64.certified 8 (by decide +kernel)⟩

def strip249Box0 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-168509/100000), (-19687/25000)⟩, (19267/100000), (88027/100000), (25233/50000), (77221/100000), (19267/100000), (2699/20000), (178425183770096705813612813419118232331747116173525599909/141199989597354561179027141062917424096108459265500000000), ⟨(570852807/1250000000), (471048423/1000000000)⟩, ⟨(-79375898711307/100000000000000), (-11238379211409/31250000000000)⟩⟩,
   [⟨⟨(83/280), (499/1680)⟩, [strip249Cell0, strip249Cell1, strip249Cell2]⟩,
    ⟨⟨(499/1680), (25/84)⟩, [strip249Cell0, strip249Cell1, strip249Cell3]⟩]⟩

theorem strip249Box0_checked : strip249Box0.check 15 = true := by decide +kernel

def strip249Box1 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-170191/100000), (-19687/25000)⟩, (23059/100000), (85553/100000), (27017/50000), (81/100), (23059/100000), (15563/100000), (132106917974368088837596011804317842374787675701232552450601/105380633348480295422391132140768269700743796320842000000000), ⟨(570852807/1250000000), (4737241991/10000000000)⟩, ⟨(-806235951690281/1000000000000000), (-11238379211409/31250000000000)⟩⟩,
   [⟨⟨(83/280), (139168066711409/468750000000000)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell8]⟩,
    ⟨⟨(139168066711409/468750000000000), (499/1680)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell8, strip249Cell9]⟩,
    ⟨⟨(499/1680), (1997/6720)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell10, strip249Cell11]⟩,
    ⟨⟨(1997/6720), (333/1120)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell10, strip249Cell12]⟩,
    ⟨⟨(333/1120), (1999/6720)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell10, strip249Cell13]⟩,
    ⟨⟨(1999/6720), (25/84)⟩, [strip249Cell4, strip249Cell5, strip249Cell6, strip249Cell7, strip249Cell10, strip249Cell14]⟩]⟩

theorem strip249Box1_checked : strip249Box1.check 15 = true := by decide +kernel

def strip249Box2 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-78749/100000), (39097/100000)⟩, (7903/50000), (9017/10000), (5429/12500), (68089/100000), (7903/50000), (539/5000), (145441351321992014028957232065044824913211657730913055673247/114926221940080840813634549260223898158589695821719000000000), ⟨(570852807/1250000000), (4685928761/10000000000)⟩, ⟨(-369012203999989/1000000000000000), (183205756768817/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (499/1680)⟩, [strip249Cell15, strip249Cell16, strip249Cell18, strip249Cell19, strip249Cell20]⟩,
    ⟨⟨(499/1680), (25/84)⟩, [strip249Cell15, strip249Cell17, strip249Cell18, strip249Cell19, strip249Cell20]⟩]⟩

theorem strip249Box2_checked : strip249Box2.check 15 = true := by decide +kernel

def strip249Box3 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-78749/100000), (39097/100000)⟩, (5623/25000), (21469/25000), (6637/12500), (631/800), (5623/25000), (15937/100000), (12961/9600), ⟨(570852807/1250000000), (4733250647/10000000000)⟩, ⟨(-372738755200603/1000000000000000), (185055900545759/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (1993/6720)⟩, [strip249Cell21, strip249Cell22, strip249Cell23, strip249Cell33, strip249Cell35, strip249Cell41, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(1993/6720), (997/3360)⟩, [strip249Cell21, strip249Cell22, strip249Cell24, strip249Cell34, strip249Cell36, strip249Cell41, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(997/3360), (19/64)⟩, [strip249Cell21, strip249Cell25, strip249Cell26, strip249Cell37, strip249Cell39, strip249Cell41, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(19/64), (499/1680)⟩, [strip249Cell21, strip249Cell25, strip249Cell27, strip249Cell38, strip249Cell40, strip249Cell41, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(499/1680), (1997/6720)⟩, [strip249Cell28, strip249Cell29, strip249Cell30, strip249Cell42, strip249Cell44, strip249Cell49, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(1997/6720), (333/1120)⟩, [strip249Cell28, strip249Cell29, strip249Cell31, strip249Cell43, strip249Cell45, strip249Cell49, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(333/1120), (1999/6720)⟩, [strip249Cell28, strip249Cell32, strip249Cell46, strip249Cell47, strip249Cell49, strip249Cell50, strip249Cell51, strip249Cell52]⟩,
    ⟨⟨(1999/6720), (25/84)⟩, [strip249Cell28, strip249Cell32, strip249Cell46, strip249Cell48, strip249Cell49, strip249Cell50, strip249Cell51, strip249Cell52]⟩]⟩

theorem strip249Box3_checked : strip249Box3.check 15 = true := by decide +kernel

def strip249Box4 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-78749/100000), (39097/100000)⟩, (17647/100000), (44531/50000), (23363/50000), (35767/50000), (17647/100000), (12053/100000), (184601282506401209872419965934104467823916021849843430427/146080049736636824120401693656534126577516918777600000000), ⟨(570852807/1250000000), (4699006457/10000000000)⟩, ⟨(-370042059482293/1000000000000000), (183717055449329/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (499/1680)⟩, [strip249Cell53, strip249Cell55, strip249Cell57, strip249Cell58, strip249Cell59]⟩,
    ⟨⟨(499/1680), (25/84)⟩, [strip249Cell54, strip249Cell56, strip249Cell57, strip249Cell58, strip249Cell59]⟩]⟩

theorem strip249Box4_checked : strip249Box4.check 15 = true := by decide +kernel

def strip249Box5 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-78749/100000), (39097/100000)⟩, (1249/6250), (21963/25000), (10231/25000), (72449/100000), (1249/6250), (13237/100000), (15361/12000), ⟨(570852807/1250000000), (4715555289/10000000000)⟩, ⟨(-371345263453461/1000000000000000), (184364065134033/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (499/1680)⟩, [strip249Cell60, strip249Cell62, strip249Cell64, strip249Cell66, strip249Cell67]⟩,
    ⟨⟨(499/1680), (25/84)⟩, [strip249Cell61, strip249Cell63, strip249Cell65, strip249Cell66, strip249Cell67]⟩]⟩

theorem strip249Box5_checked : strip249Box5.check 15 = true := by decide +kernel

def strip249Box6 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(4887/12500), (156941/100000)⟩, (2847/12500), (17121/20000), (54733/100000), (16363/20000), (2847/12500), (102/625), (1009015792897497340827843052748758465346146523823654758567/799819896428594996335346306445441040068173591034000000000), ⟨(570852807/1250000000), (4735250259/10000000000)⟩, ⟨(2789757667809/15625000000000), (743154910897719/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell68, strip249Cell69, strip249Cell70]⟩]⟩

theorem strip249Box6_checked : strip249Box6.check 15 = true := by decide +kernel

def strip249Box7 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(4887/12500), (73081/50000)⟩, (3697/20000), (88617/100000), (23869/50000), (73387/100000), (3697/20000), (123/1000), (1875427836063284729709977418388872634247074379931915599897/1489085253962024060304356030891080240759867085903000000000), ⟨(570852807/1250000000), (4704947221/10000000000)⟩, ⟨(2789757667809/15625000000000), (343842247857901/500000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell71, strip249Cell72]⟩]⟩

theorem strip249Box7_checked : strip249Box7.check 15 = true := by decide +kernel

def strip249Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip249Box0, strip249Box0_checked⟩,
   ⟨strip249Box1, strip249Box1_checked⟩,
   ⟨strip249Box2, strip249Box2_checked⟩,
   ⟨strip249Box3, strip249Box3_checked⟩,
   ⟨strip249Box4, strip249Box4_checked⟩,
   ⟨strip249Box5, strip249Box5_checked⟩,
   ⟨strip249Box6, strip249Box6_checked⟩,
   ⟨strip249Box7, strip249Box7_checked⟩]

end Sharp.Step15.CountPlacement
