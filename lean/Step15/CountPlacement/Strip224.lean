module

public import Step15.Cover.Strip224

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip224Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(4/15), (449/1680)⟩, ⟨(3/16), (7/32)⟩, strip224From0.certified 0 (by decide +kernel)⟩

def strip224Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(4/15), (449/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip224From0.certified 1 (by decide +kernel)⟩

def strip224Cell2 : CountRectangle :=
  ⟨2, 3, ⟨(449/1680), (8368073359969/31250000000000)⟩, ⟨(3/16), (7/32)⟩, strip224From0.certified 2 (by decide +kernel)⟩

def strip224Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(449/1680), (15/56)⟩, ⟨(-25/32), (-3/4)⟩, strip224From0.certified 3 (by decide +kernel)⟩

def strip224Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-5/8)⟩, strip224From0.certified 4 (by decide +kernel)⟩

def strip224Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(4/15), (15/56)⟩, ⟨(-5/8), (-1/2)⟩, strip224From0.certified 5 (by decide +kernel)⟩

def strip224Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), (-3/8)⟩, strip224From0.certified 6 (by decide +kernel)⟩

def strip224Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/8), (-5/16)⟩, strip224From0.certified 7 (by decide +kernel)⟩

def strip224Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(4/15), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 8 (by decide +kernel)⟩

def strip224Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 9 (by decide +kernel)⟩

def strip224Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), (-1/4)⟩, strip224From0.certified 10 (by decide +kernel)⟩

def strip224Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/8), (-5/16)⟩, strip224From0.certified 11 (by decide +kernel)⟩

def strip224Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(4/15), (15/56)⟩, ⟨(-5/16), (-1/4)⟩, strip224From0.certified 12 (by decide +kernel)⟩

def strip224Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/4), 0⟩, strip224From0.certified 13 (by decide +kernel)⟩

def strip224Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(4/15), (15/56)⟩, ⟨0, (1/8)⟩, strip224From0.certified 14 (by decide +kernel)⟩

def strip224Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(4/15), (449/1680)⟩, ⟨(1/8), (3/16)⟩, strip224From0.certified 15 (by decide +kernel)⟩

def strip224Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(449/1680), (15/56)⟩, ⟨(1/8), (3/16)⟩, strip224From16.certified 0 (by decide +kernel)⟩

def strip224Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(100340612892661/375000000000000), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From16.certified 1 (by decide +kernel)⟩

def strip224Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(4/15), (449/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip224From16.certified 2 (by decide +kernel)⟩

def strip224Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(449/1680), (15/56)⟩, ⟨(-3/8), (-5/16)⟩, strip224From16.certified 3 (by decide +kernel)⟩

def strip224Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(4/15), (1793/6720)⟩, ⟨(-5/16), (-19/64)⟩, strip224From16.certified 4 (by decide +kernel)⟩

def strip224Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(1793/6720), (299/1120)⟩, ⟨(-5/16), (-19/64)⟩, strip224From16.certified 5 (by decide +kernel)⟩

def strip224Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(4/15), (1793/6720)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 6 (by decide +kernel)⟩

def strip224Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(1793/6720), (3587/13440)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 7 (by decide +kernel)⟩

def strip224Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(3587/13440), (299/1120)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 8 (by decide +kernel)⟩

def strip224Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(299/1120), (359/1344)⟩, ⟨(-5/16), (-19/64)⟩, strip224From16.certified 9 (by decide +kernel)⟩

def strip224Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(359/1344), (449/1680)⟩, ⟨(-5/16), (-19/64)⟩, strip224From16.certified 10 (by decide +kernel)⟩

def strip224Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(299/1120), (3589/13440)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 11 (by decide +kernel)⟩

def strip224Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(3589/13440), (359/1344)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 12 (by decide +kernel)⟩

def strip224Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(359/1344), (171/640)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 13 (by decide +kernel)⟩

def strip224Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(171/640), (449/1680)⟩, ⟨(-19/64), (-9/32)⟩, strip224From16.certified 14 (by decide +kernel)⟩

def strip224Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(4/15), (299/1120)⟩, ⟨(-9/32), (-1/4)⟩, strip224From16.certified 15 (by decide +kernel)⟩

def strip224Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(299/1120), (449/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip224From32.certified 0 (by decide +kernel)⟩

def strip224Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(449/1680), (599/2240)⟩, ⟨(-5/16), (-19/64)⟩, strip224From32.certified 1 (by decide +kernel)⟩

def strip224Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(599/2240), (899/3360)⟩, ⟨(-5/16), (-19/64)⟩, strip224From32.certified 2 (by decide +kernel)⟩

def strip224Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(449/1680), (3593/13440)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 3 (by decide +kernel)⟩

def strip224Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(3593/13440), (599/2240)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 4 (by decide +kernel)⟩

def strip224Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(599/2240), (719/2688)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 5 (by decide +kernel)⟩

def strip224Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(719/2688), (899/3360)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 6 (by decide +kernel)⟩

def strip224Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(899/3360), (257/960)⟩, ⟨(-5/16), (-19/64)⟩, strip224From32.certified 7 (by decide +kernel)⟩

def strip224Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(257/960), (15/56)⟩, ⟨(-5/16), (-19/64)⟩, strip224From32.certified 8 (by decide +kernel)⟩

def strip224Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(899/3360), (1199/4480)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 9 (by decide +kernel)⟩

def strip224Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(1199/4480), (257/960)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 10 (by decide +kernel)⟩

def strip224Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(257/960), (3599/13440)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 11 (by decide +kernel)⟩

def strip224Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(3599/13440), (15/56)⟩, ⟨(-19/64), (-9/32)⟩, strip224From32.certified 12 (by decide +kernel)⟩

def strip224Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(449/1680), (899/3360)⟩, ⟨(-9/32), (-1/4)⟩, strip224From32.certified 13 (by decide +kernel)⟩

def strip224Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(899/3360), (15/56)⟩, ⟨(-9/32), (-1/4)⟩, strip224From32.certified 14 (by decide +kernel)⟩

def strip224Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(4/15), (449/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip224From32.certified 15 (by decide +kernel)⟩

def strip224Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(449/1680), (15/56)⟩, ⟨(-1/4), (-3/16)⟩, strip224From48.certified 0 (by decide +kernel)⟩

def strip224Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/16), (-1/8)⟩, strip224From48.certified 1 (by decide +kernel)⟩

def strip224Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/8), 0⟩, strip224From48.certified 2 (by decide +kernel)⟩

def strip224Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(4/15), (15/56)⟩, ⟨0, (1/8)⟩, strip224From48.certified 3 (by decide +kernel)⟩

def strip224Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(4/15), (449/1680)⟩, ⟨(1/8), (3/16)⟩, strip224From48.certified 4 (by decide +kernel)⟩

def strip224Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(449/1680), (15/56)⟩, ⟨(1/8), (5/32)⟩, strip224From48.certified 5 (by decide +kernel)⟩

def strip224Cell54 : CountRectangle :=
  ⟨54, 4, ⟨(449/1680), (899/3360)⟩, ⟨(5/32), (3/16)⟩, strip224From48.certified 6 (by decide +kernel)⟩

def strip224Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(899/3360), (15/56)⟩, ⟨(5/32), (3/16)⟩, strip224From48.certified 7 (by decide +kernel)⟩

def strip224Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(802642037598923/3000000000000000), (15/56)⟩, ⟨(3/16), (13/64)⟩, strip224From48.certified 8 (by decide +kernel)⟩

def strip224Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(4/15), (449/1680)⟩, ⟨(1/8), (3/16)⟩, strip224From48.certified 9 (by decide +kernel)⟩

def strip224Cell58 : CountRectangle :=
  ⟨58, 4, ⟨(449/1680), (15/56)⟩, ⟨(1/8), (3/16)⟩, strip224From48.certified 10 (by decide +kernel)⟩

def strip224Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(4/15), (449/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip224From48.certified 11 (by decide +kernel)⟩

def strip224Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(449/1680), (15/56)⟩, ⟨(-13/16), (-25/32)⟩, strip224From48.certified 12 (by decide +kernel)⟩

def strip224Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(449/1680), (15/56)⟩, ⟨(-25/32), (-3/4)⟩, strip224From48.certified 13 (by decide +kernel)⟩

def strip224Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From48.certified 14 (by decide +kernel)⟩

def strip224Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From48.certified 15 (by decide +kernel)⟩

def strip224Cell64 : CountRectangle :=
  ⟨64, 4, ⟨(4/15), (449/1680)⟩, ⟨(1/8), (3/16)⟩, strip224From64.certified 0 (by decide +kernel)⟩

def strip224Cell65 : CountRectangle :=
  ⟨65, 4, ⟨(449/1680), (15/56)⟩, ⟨(1/8), (3/16)⟩, strip224From64.certified 1 (by decide +kernel)⟩

def strip224Cell66 : CountRectangle :=
  ⟨66, 4, ⟨(4/15), (299/1120)⟩, ⟨(3/16), (7/32)⟩, strip224From64.certified 2 (by decide +kernel)⟩

def strip224Cell67 : CountRectangle :=
  ⟨67, 4, ⟨(299/1120), (449/1680)⟩, ⟨(3/16), (7/32)⟩, strip224From64.certified 3 (by decide +kernel)⟩

def strip224Cell68 : CountRectangle :=
  ⟨68, 5, ⟨(4/15), (449/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip224From64.certified 4 (by decide +kernel)⟩

def strip224Cell69 : CountRectangle :=
  ⟨69, 4, ⟨(449/1680), (899/3360)⟩, ⟨(3/16), (7/32)⟩, strip224From64.certified 5 (by decide +kernel)⟩

def strip224Cell70 : CountRectangle :=
  ⟨70, 4, ⟨(899/3360), (15/56)⟩, ⟨(3/16), (7/32)⟩, strip224From64.certified 6 (by decide +kernel)⟩

def strip224Cell71 : CountRectangle :=
  ⟨71, 5, ⟨(449/1680), (15/56)⟩, ⟨(-25/32), (-3/4)⟩, strip224From64.certified 7 (by decide +kernel)⟩

def strip224Cell72 : CountRectangle :=
  ⟨72, 5, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From64.certified 8 (by decide +kernel)⟩

def strip224Cell73 : CountRectangle :=
  ⟨73, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From64.certified 9 (by decide +kernel)⟩

def strip224Box0 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-8663/5000), (-80761/100000)⟩, (2997/12500), (85507/100000), (59289/100000), (11013/12500), (2997/12500), (7547/50000), (10835125367040873290496755117567212334615037729/8102489531600880262562813305530015637600000000), ⟨(4422166387/10000000000), (575670389/1250000000)⟩, ⟨(-4987032579907/6250000000000), (-357138579580507/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (449/1680)⟩, [strip224Cell0, strip224Cell1, strip224Cell4, strip224Cell5, strip224Cell6, strip224Cell7]⟩,
    ⟨⟨(449/1680), (8368073359969/31250000000000)⟩, [strip224Cell2, strip224Cell3, strip224Cell4, strip224Cell5, strip224Cell6, strip224Cell7]⟩,
    ⟨⟨(8368073359969/31250000000000), (15/56)⟩, [strip224Cell3, strip224Cell4, strip224Cell5, strip224Cell6, strip224Cell7]⟩]⟩

theorem strip224Box0_checked : strip224Box0.check 15 = true := by decide +kernel

def strip224Box1 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (682/3125), (43569/50000), (6649/12500), (40339/50000), (682/3125), (161/1250), (8015101181746689303894605370512226906031124915290913097077/6001571458589674982799526651416905174988860919172400000000), ⟨(4422166387/10000000000), (4589760639/10000000000)⟩, ⟨(-395825547267999/500000000000000), (-357138579580507/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell8, strip224Cell9, strip224Cell10]⟩]⟩

theorem strip224Box1_checked : strip224Box1.check 15 = true := by decide +kernel

def strip224Box2 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-40381/50000), (7551/20000)⟩, (2997/12500), (85507/100000), (58153/100000), (42337/50000), (2997/12500), (7501/50000), (10835125367040873290496755117567212334615037729/8102489531600880262562813305530015637600000000), ⟨(4422166387/10000000000), (575670389/1250000000)⟩, ⟨(-23246145978209/62500000000000), (4346887107339/25000000000000)⟩⟩,
   [⟨⟨(4/15), (449/1680)⟩, [strip224Cell11, strip224Cell12, strip224Cell13, strip224Cell14, strip224Cell15]⟩,
    ⟨⟨(449/1680), (100340612892661/375000000000000)⟩, [strip224Cell11, strip224Cell12, strip224Cell13, strip224Cell14, strip224Cell16]⟩,
    ⟨⟨(100340612892661/375000000000000), (15/56)⟩, [strip224Cell11, strip224Cell12, strip224Cell13, strip224Cell14, strip224Cell16, strip224Cell17]⟩]⟩

theorem strip224Box2_checked : strip224Box2.check 15 = true := by decide +kernel

def strip224Box3 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-40381/50000), (7551/20000)⟩, (12747/50000), (84613/100000), (54101/100000), (9861/12500), (12747/50000), (15251/100000), (493935380158777388420533219279944275274996691289/371589874167633752450314873550993459429600000000), ⟨(4422166387/10000000000), (4616337227/10000000000)⟩, ⟨(-186412313563487/500000000000000), (34857962401077/200000000000000)⟩⟩,
   [⟨⟨(4/15), (1793/6720)⟩, [strip224Cell18, strip224Cell20, strip224Cell22, strip224Cell31, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(1793/6720), (3587/13440)⟩, [strip224Cell18, strip224Cell21, strip224Cell23, strip224Cell31, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(3587/13440), (299/1120)⟩, [strip224Cell18, strip224Cell21, strip224Cell24, strip224Cell31, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(299/1120), (3589/13440)⟩, [strip224Cell18, strip224Cell25, strip224Cell27, strip224Cell32, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(3589/13440), (359/1344)⟩, [strip224Cell18, strip224Cell25, strip224Cell28, strip224Cell32, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(359/1344), (171/640)⟩, [strip224Cell18, strip224Cell26, strip224Cell29, strip224Cell32, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(171/640), (449/1680)⟩, [strip224Cell18, strip224Cell26, strip224Cell30, strip224Cell32, strip224Cell47, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell52]⟩,
    ⟨⟨(449/1680), (3593/13440)⟩, [strip224Cell19, strip224Cell33, strip224Cell35, strip224Cell45, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell54]⟩,
    ⟨⟨(3593/13440), (599/2240)⟩, [strip224Cell19, strip224Cell33, strip224Cell36, strip224Cell45, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell54]⟩,
    ⟨⟨(599/2240), (719/2688)⟩, [strip224Cell19, strip224Cell34, strip224Cell37, strip224Cell45, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell54]⟩,
    ⟨⟨(719/2688), (802642037598923/3000000000000000)⟩, [strip224Cell19, strip224Cell34, strip224Cell38, strip224Cell45, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell54]⟩,
    ⟨⟨(802642037598923/3000000000000000), (899/3360)⟩, [strip224Cell19, strip224Cell34, strip224Cell38, strip224Cell45, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell54, strip224Cell56]⟩,
    ⟨⟨(899/3360), (1199/4480)⟩, [strip224Cell19, strip224Cell39, strip224Cell41, strip224Cell46, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell55, strip224Cell56]⟩,
    ⟨⟨(1199/4480), (257/960)⟩, [strip224Cell19, strip224Cell39, strip224Cell42, strip224Cell46, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell55, strip224Cell56]⟩,
    ⟨⟨(257/960), (3599/13440)⟩, [strip224Cell19, strip224Cell40, strip224Cell43, strip224Cell46, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell55, strip224Cell56]⟩,
    ⟨⟨(3599/13440), (15/56)⟩, [strip224Cell19, strip224Cell40, strip224Cell44, strip224Cell46, strip224Cell48, strip224Cell49, strip224Cell50, strip224Cell51, strip224Cell53, strip224Cell55, strip224Cell56]⟩]⟩

theorem strip224Box3_checked : strip224Box3.check 15 = true := by decide +kernel

def strip224Box4 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(18877/50000), (15627/10000)⟩, (2997/12500), (85507/100000), (29519/50000), (17491/20000), (2997/12500), (377/2500), (10835125367040873290496755117567212334615037729/8102489531600880262562813305530015637600000000), ⟨(4422166387/10000000000), (575670389/1250000000)⟩, ⟨(83477234887399/500000000000000), (8996001168903/12500000000000)⟩⟩,
   [⟨⟨(4/15), (449/1680)⟩, [strip224Cell57, strip224Cell59, strip224Cell62, strip224Cell63]⟩,
    ⟨⟨(449/1680), (15/56)⟩, [strip224Cell58, strip224Cell60, strip224Cell61, strip224Cell62, strip224Cell63]⟩]⟩

theorem strip224Box4_checked : strip224Box4.check 15 = true := by decide +kernel

def strip224Box5 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(18877/50000), (15627/10000)⟩, (3089/12500), (21291/25000), (27239/50000), (10129/12500), (3089/12500), (462/3125), (123982922284571802103141722811165271476657007423/93179551877822396395775400587630142682200000000), ⟨(4422166387/10000000000), (4610687157/10000000000)⟩, ⟨(83477234887399/500000000000000), (72051208202439/100000000000000)⟩⟩,
   [⟨⟨(4/15), (299/1120)⟩, [strip224Cell64, strip224Cell66, strip224Cell68, strip224Cell72, strip224Cell73]⟩,
    ⟨⟨(299/1120), (449/1680)⟩, [strip224Cell64, strip224Cell67, strip224Cell68, strip224Cell72, strip224Cell73]⟩,
    ⟨⟨(449/1680), (899/3360)⟩, [strip224Cell65, strip224Cell69, strip224Cell71, strip224Cell72, strip224Cell73]⟩,
    ⟨⟨(899/3360), (15/56)⟩, [strip224Cell65, strip224Cell70, strip224Cell71, strip224Cell72, strip224Cell73]⟩]⟩

theorem strip224Box5_checked : strip224Box5.check 15 = true := by decide +kernel

def strip224Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip224Box0, strip224Box0_checked⟩,
   ⟨strip224Box1, strip224Box1_checked⟩,
   ⟨strip224Box2, strip224Box2_checked⟩,
   ⟨strip224Box3, strip224Box3_checked⟩,
   ⟨strip224Box4, strip224Box4_checked⟩,
   ⟨strip224Box5, strip224Box5_checked⟩]

end Sharp.Step15.CountPlacement
