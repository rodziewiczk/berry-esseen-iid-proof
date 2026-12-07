module

public import Seventeen.Cover.Strip281

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip281Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 0 (by decide +kernel)⟩

def strip281Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(281/840), (563/1680)⟩, ⟨0, (1/16)⟩, strip281From0.certified 1 (by decide +kernel)⟩

def strip281Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(563/1680), (47/140)⟩, ⟨0, (1/16)⟩, strip281From0.certified 2 (by decide +kernel)⟩

def strip281Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(281/840), (75/224)⟩, ⟨(1/16), (3/32)⟩, strip281From0.certified 3 (by decide +kernel)⟩

def strip281Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(75/224), (563/1680)⟩, ⟨(1/16), (3/32)⟩, strip281From0.certified 4 (by decide +kernel)⟩

def strip281Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(281/840), (75/224)⟩, ⟨(3/32), (1/8)⟩, strip281From0.certified 5 (by decide +kernel)⟩

def strip281Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(75/224), (563/1680)⟩, ⟨(3/32), (1/8)⟩, strip281From0.certified 6 (by decide +kernel)⟩

def strip281Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(563/1680), (161/480)⟩, ⟨(1/16), (3/32)⟩, strip281From0.certified 7 (by decide +kernel)⟩

def strip281Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(161/480), (47/140)⟩, ⟨(1/16), (3/32)⟩, strip281From0.certified 8 (by decide +kernel)⟩

def strip281Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(563/1680), (161/480)⟩, ⟨(3/32), (1/8)⟩, strip281From0.certified 9 (by decide +kernel)⟩

def strip281Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(161/480), (47/140)⟩, ⟨(3/32), (1/8)⟩, strip281From0.certified 10 (by decide +kernel)⟩

def strip281Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(281/840), (2249/6720)⟩, ⟨(1/8), (9/64)⟩, strip281From0.certified 11 (by decide +kernel)⟩

def strip281Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(2249/6720), (75/224)⟩, ⟨(1/8), (9/64)⟩, strip281From0.certified 12 (by decide +kernel)⟩

def strip281Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(281/840), (2249/6720)⟩, ⟨(9/64), (5/32)⟩, strip281From0.certified 13 (by decide +kernel)⟩

def strip281Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2249/6720), (75/224)⟩, ⟨(9/64), (5/32)⟩, strip281From0.certified 14 (by decide +kernel)⟩

def strip281Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(75/224), (2251/6720)⟩, ⟨(1/8), (9/64)⟩, strip281From0.certified 15 (by decide +kernel)⟩

def strip281Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2251/6720), (563/1680)⟩, ⟨(1/8), (9/64)⟩, strip281From16.certified 0 (by decide +kernel)⟩

def strip281Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(75/224), (2251/6720)⟩, ⟨(9/64), (5/32)⟩, strip281From16.certified 1 (by decide +kernel)⟩

def strip281Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(2251/6720), (563/1680)⟩, ⟨(9/64), (5/32)⟩, strip281From16.certified 2 (by decide +kernel)⟩

def strip281Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(281/840), (1499/4480)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 3 (by decide +kernel)⟩

def strip281Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1499/4480), (2249/6720)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 4 (by decide +kernel)⟩

def strip281Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2249/6720), (4499/13440)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 5 (by decide +kernel)⟩

def strip281Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(4499/13440), (75/224)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 6 (by decide +kernel)⟩

def strip281Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(281/840), (1499/4480)⟩, ⟨(11/64), (3/16)⟩, strip281From16.certified 7 (by decide +kernel)⟩

def strip281Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1499/4480), (2249/6720)⟩, ⟨(11/64), (3/16)⟩, strip281From16.certified 8 (by decide +kernel)⟩

def strip281Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2249/6720), (4499/13440)⟩, ⟨(11/64), (3/16)⟩, strip281From16.certified 9 (by decide +kernel)⟩

def strip281Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(4499/13440), (75/224)⟩, ⟨(11/64), (3/16)⟩, strip281From16.certified 10 (by decide +kernel)⟩

def strip281Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(75/224), (643/1920)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 11 (by decide +kernel)⟩

def strip281Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(643/1920), (2251/6720)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 12 (by decide +kernel)⟩

def strip281Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(2251/6720), (1501/4480)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 13 (by decide +kernel)⟩

def strip281Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1501/4480), (563/1680)⟩, ⟨(5/32), (11/64)⟩, strip281From16.certified 14 (by decide +kernel)⟩

def strip281Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(75/224), (643/1920)⟩, ⟨(11/64), (3/16)⟩, strip281From16.certified 15 (by decide +kernel)⟩

def strip281Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(643/1920), (2251/6720)⟩, ⟨(11/64), (3/16)⟩, strip281From32.certified 0 (by decide +kernel)⟩

def strip281Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(2251/6720), (1501/4480)⟩, ⟨(11/64), (3/16)⟩, strip281From32.certified 1 (by decide +kernel)⟩

def strip281Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(1501/4480), (563/1680)⟩, ⟨(11/64), (3/16)⟩, strip281From32.certified 2 (by decide +kernel)⟩

def strip281Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(563/1680), (751/2240)⟩, ⟨(1/8), (9/64)⟩, strip281From32.certified 3 (by decide +kernel)⟩

def strip281Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(751/2240), (161/480)⟩, ⟨(1/8), (9/64)⟩, strip281From32.certified 4 (by decide +kernel)⟩

def strip281Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(563/1680), (751/2240)⟩, ⟨(9/64), (5/32)⟩, strip281From32.certified 5 (by decide +kernel)⟩

def strip281Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(751/2240), (161/480)⟩, ⟨(9/64), (5/32)⟩, strip281From32.certified 6 (by decide +kernel)⟩

def strip281Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(161/480), (451/1344)⟩, ⟨(1/8), (9/64)⟩, strip281From32.certified 7 (by decide +kernel)⟩

def strip281Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(451/1344), (47/140)⟩, ⟨(1/8), (9/64)⟩, strip281From32.certified 8 (by decide +kernel)⟩

def strip281Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(161/480), (451/1344)⟩, ⟨(9/64), (5/32)⟩, strip281From32.certified 9 (by decide +kernel)⟩

def strip281Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(451/1344), (47/140)⟩, ⟨(9/64), (5/32)⟩, strip281From32.certified 10 (by decide +kernel)⟩

def strip281Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(563/1680), (901/2688)⟩, ⟨(5/32), (11/64)⟩, strip281From32.certified 11 (by decide +kernel)⟩

def strip281Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(901/2688), (751/2240)⟩, ⟨(5/32), (11/64)⟩, strip281From32.certified 12 (by decide +kernel)⟩

def strip281Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(751/2240), (4507/13440)⟩, ⟨(5/32), (11/64)⟩, strip281From32.certified 13 (by decide +kernel)⟩

def strip281Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(4507/13440), (161/480)⟩, ⟨(5/32), (11/64)⟩, strip281From32.certified 14 (by decide +kernel)⟩

def strip281Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(563/1680), (901/2688)⟩, ⟨(11/64), (3/16)⟩, strip281From32.certified 15 (by decide +kernel)⟩

def strip281Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(901/2688), (751/2240)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 0 (by decide +kernel)⟩

def strip281Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(751/2240), (4507/13440)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 1 (by decide +kernel)⟩

def strip281Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(4507/13440), (161/480)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 2 (by decide +kernel)⟩

def strip281Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(161/480), (451/1344)⟩, ⟨(5/32), (11/64)⟩, strip281From48.certified 3 (by decide +kernel)⟩

def strip281Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(451/1344), (47/140)⟩, ⟨(5/32), (11/64)⟩, strip281From48.certified 4 (by decide +kernel)⟩

def strip281Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(161/480), (1503/4480)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 5 (by decide +kernel)⟩

def strip281Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(1503/4480), (451/1344)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 6 (by decide +kernel)⟩

def strip281Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(451/1344), (4511/13440)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 7 (by decide +kernel)⟩

def strip281Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(4511/13440), (47/140)⟩, ⟨(11/64), (3/16)⟩, strip281From48.certified 8 (by decide +kernel)⟩

def strip281Cell57 : CountRectangle :=
  ⟨57, 6, ⟨(281/840), (75/224)⟩, ⟨(-13/16), (-25/32)⟩, strip281From48.certified 9 (by decide +kernel)⟩

def strip281Cell58 : CountRectangle :=
  ⟨58, 6, ⟨(75/224), (563/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip281From48.certified 10 (by decide +kernel)⟩

def strip281Cell59 : CountRectangle :=
  ⟨59, 6, ⟨(281/840), (563/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip281From48.certified 11 (by decide +kernel)⟩

def strip281Cell60 : CountRectangle :=
  ⟨60, 6, ⟨(563/1680), (161/480)⟩, ⟨(-13/16), (-25/32)⟩, strip281From48.certified 12 (by decide +kernel)⟩

def strip281Cell61 : CountRectangle :=
  ⟨61, 6, ⟨(161/480), (47/140)⟩, ⟨(-13/16), (-25/32)⟩, strip281From48.certified 13 (by decide +kernel)⟩

def strip281Cell62 : CountRectangle :=
  ⟨62, 6, ⟨(563/1680), (47/140)⟩, ⟨(-25/32), (-3/4)⟩, strip281From48.certified 14 (by decide +kernel)⟩

def strip281Cell63 : CountRectangle :=
  ⟨63, 6, ⟨(281/840), (47/140)⟩, ⟨(-3/4), (-1/2)⟩, strip281From48.certified 15 (by decide +kernel)⟩

def strip281Cell64 : CountRectangle :=
  ⟨64, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), (-1/4)⟩, strip281From64.certified 0 (by decide +kernel)⟩

def strip281Cell65 : CountRectangle :=
  ⟨65, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/4), 0⟩, strip281From64.certified 1 (by decide +kernel)⟩

def strip281Cell66 : CountRectangle :=
  ⟨66, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From64.certified 2 (by decide +kernel)⟩

def strip281Cell67 : CountRectangle :=
  ⟨67, 6, ⟨(281/840), (47/140)⟩, ⟨0, (1/2)⟩, strip281From64.certified 3 (by decide +kernel)⟩

def strip281Box0 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-180979/100000), (4513/12500)⟩, (17927/100000), (89587/100000), (21729/50000), (8197/12500), (17927/100000), (1737/12500), (821163124249/700000000000), ⟨(29488983/62500000), (2416378997/5000000000)⟩, ⟨(-437313854498063/500000000000000), (10905118413461/62500000000000)⟩⟩,
   [⟨⟨(281/840), (1499/4480)⟩, [strip281Cell0, strip281Cell1, strip281Cell3, strip281Cell5, strip281Cell11, strip281Cell13, strip281Cell19, strip281Cell23, strip281Cell57, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(1499/4480), (2249/6720)⟩, [strip281Cell0, strip281Cell1, strip281Cell3, strip281Cell5, strip281Cell11, strip281Cell13, strip281Cell20, strip281Cell24, strip281Cell57, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(2249/6720), (4499/13440)⟩, [strip281Cell0, strip281Cell1, strip281Cell3, strip281Cell5, strip281Cell12, strip281Cell14, strip281Cell21, strip281Cell25, strip281Cell57, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(4499/13440), (75/224)⟩, [strip281Cell0, strip281Cell1, strip281Cell3, strip281Cell5, strip281Cell12, strip281Cell14, strip281Cell22, strip281Cell26, strip281Cell57, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(75/224), (643/1920)⟩, [strip281Cell0, strip281Cell1, strip281Cell4, strip281Cell6, strip281Cell15, strip281Cell17, strip281Cell27, strip281Cell31, strip281Cell58, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(643/1920), (2251/6720)⟩, [strip281Cell0, strip281Cell1, strip281Cell4, strip281Cell6, strip281Cell15, strip281Cell17, strip281Cell28, strip281Cell32, strip281Cell58, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(2251/6720), (1501/4480)⟩, [strip281Cell0, strip281Cell1, strip281Cell4, strip281Cell6, strip281Cell16, strip281Cell18, strip281Cell29, strip281Cell33, strip281Cell58, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(1501/4480), (563/1680)⟩, [strip281Cell0, strip281Cell1, strip281Cell4, strip281Cell6, strip281Cell16, strip281Cell18, strip281Cell30, strip281Cell34, strip281Cell58, strip281Cell59, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(563/1680), (901/2688)⟩, [strip281Cell0, strip281Cell2, strip281Cell7, strip281Cell9, strip281Cell35, strip281Cell37, strip281Cell43, strip281Cell47, strip281Cell60, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(901/2688), (751/2240)⟩, [strip281Cell0, strip281Cell2, strip281Cell7, strip281Cell9, strip281Cell35, strip281Cell37, strip281Cell44, strip281Cell48, strip281Cell60, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(751/2240), (4507/13440)⟩, [strip281Cell0, strip281Cell2, strip281Cell7, strip281Cell9, strip281Cell36, strip281Cell38, strip281Cell45, strip281Cell49, strip281Cell60, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(4507/13440), (161/480)⟩, [strip281Cell0, strip281Cell2, strip281Cell7, strip281Cell9, strip281Cell36, strip281Cell38, strip281Cell46, strip281Cell50, strip281Cell60, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(161/480), (1503/4480)⟩, [strip281Cell0, strip281Cell2, strip281Cell8, strip281Cell10, strip281Cell39, strip281Cell41, strip281Cell51, strip281Cell53, strip281Cell61, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(1503/4480), (451/1344)⟩, [strip281Cell0, strip281Cell2, strip281Cell8, strip281Cell10, strip281Cell39, strip281Cell41, strip281Cell51, strip281Cell54, strip281Cell61, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(451/1344), (4511/13440)⟩, [strip281Cell0, strip281Cell2, strip281Cell8, strip281Cell10, strip281Cell40, strip281Cell42, strip281Cell52, strip281Cell55, strip281Cell61, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩,
    ⟨⟨(4511/13440), (47/140)⟩, [strip281Cell0, strip281Cell2, strip281Cell8, strip281Cell10, strip281Cell40, strip281Cell42, strip281Cell52, strip281Cell56, strip281Cell61, strip281Cell62, strip281Cell63, strip281Cell64, strip281Cell65]⟩]⟩

theorem strip281Box0_checked : strip281Box0.check 17 = true := by decide +kernel

def strip281Box1 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(36103/100000), (111791/100000)⟩, (2333/25000), (23623/25000), (35339/100000), (57233/100000), (2333/25000), (7409/100000), (821163124249/700000000000), ⟨(29488983/62500000), (4780163343/10000000000)⟩, ⟨(1064640753249/6250000000000), (534379240277313/1000000000000000)⟩⟩,
   [⟨⟨(281/840), (47/140)⟩, [strip281Cell66, strip281Cell67]⟩]⟩

theorem strip281Box1_checked : strip281Box1.check 17 = true := by decide +kernel

def strip281Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip281Box0, strip281Box0_checked⟩,
   ⟨strip281Box1, strip281Box1_checked⟩]

end Sharp.Seventeen.CountPlacement
