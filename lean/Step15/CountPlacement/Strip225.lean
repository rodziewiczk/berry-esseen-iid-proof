module

public import Step15.Cover.Strip225

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip225Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(15/56), (66965992000573/250000000000000)⟩, ⟨(3/16), (7/32)⟩, strip225From0.certified 0 (by decide +kernel)⟩

def strip225Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(15/56), (451/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip225From0.certified 1 (by decide +kernel)⟩

def strip225Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(451/1680), (113/420)⟩, ⟨(-25/32), (-3/4)⟩, strip225From0.certified 2 (by decide +kernel)⟩

def strip225Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-5/8)⟩, strip225From0.certified 3 (by decide +kernel)⟩

def strip225Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(15/56), (113/420)⟩, ⟨(-5/8), (-1/2)⟩, strip225From0.certified 4 (by decide +kernel)⟩

def strip225Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-3/8)⟩, strip225From0.certified 5 (by decide +kernel)⟩

def strip225Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/8), (-5/16)⟩, strip225From0.certified 6 (by decide +kernel)⟩

def strip225Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(15/56), (113/420)⟩, ⟨(-13/16), (-3/4)⟩, strip225From0.certified 7 (by decide +kernel)⟩

def strip225Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From0.certified 8 (by decide +kernel)⟩

def strip225Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-1/4)⟩, strip225From0.certified 9 (by decide +kernel)⟩

def strip225Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/8), (-5/16)⟩, strip225From0.certified 10 (by decide +kernel)⟩

def strip225Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(15/56), (451/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip225From0.certified 11 (by decide +kernel)⟩

def strip225Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(451/1680), (113/420)⟩, ⟨(-5/16), (-1/4)⟩, strip225From0.certified 12 (by decide +kernel)⟩

def strip225Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From0.certified 13 (by decide +kernel)⟩

def strip225Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From0.certified 14 (by decide +kernel)⟩

def strip225Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(15/56), (451/1680)⟩, ⟨(1/8), (3/16)⟩, strip225From0.certified 15 (by decide +kernel)⟩

def strip225Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(451/1680), (113/420)⟩, ⟨(1/8), (5/32)⟩, strip225From16.certified 0 (by decide +kernel)⟩

def strip225Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(451/1680), (43/160)⟩, ⟨(5/32), (3/16)⟩, strip225From16.certified 1 (by decide +kernel)⟩

def strip225Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(43/160), (113/420)⟩, ⟨(5/32), (3/16)⟩, strip225From16.certified 2 (by decide +kernel)⟩

def strip225Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(15/56), (901/3360)⟩, ⟨(3/16), (7/32)⟩, strip225From16.certified 3 (by decide +kernel)⟩

def strip225Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(901/3360), (451/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip225From16.certified 4 (by decide +kernel)⟩

def strip225Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(451/1680), (43/160)⟩, ⟨(-13/16), (-25/32)⟩, strip225From16.certified 5 (by decide +kernel)⟩

def strip225Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(43/160), (113/420)⟩, ⟨(-13/16), (-25/32)⟩, strip225From16.certified 6 (by decide +kernel)⟩

def strip225Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-1/4)⟩, strip225From16.certified 7 (by decide +kernel)⟩

def strip225Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From16.certified 8 (by decide +kernel)⟩

def strip225Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From16.certified 9 (by decide +kernel)⟩

def strip225Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(15/56), (113/420)⟩, ⟨(1/8), (3/16)⟩, strip225From16.certified 10 (by decide +kernel)⟩

def strip225Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(15/56), (113/420)⟩, ⟨(-13/16), (-3/4)⟩, strip225From16.certified 11 (by decide +kernel)⟩

def strip225Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/8), (-5/16)⟩, strip225From16.certified 12 (by decide +kernel)⟩

def strip225Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(15/56), (113/420)⟩, ⟨(-5/16), (-1/4)⟩, strip225From16.certified 13 (by decide +kernel)⟩

def strip225Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From16.certified 14 (by decide +kernel)⟩

def strip225Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From16.certified 15 (by decide +kernel)⟩

def strip225Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(15/56), (113/420)⟩, ⟨(1/8), (3/16)⟩, strip225From32.certified 0 (by decide +kernel)⟩

def strip225Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(15/56), (451/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip225From32.certified 1 (by decide +kernel)⟩

def strip225Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(451/1680), (113/420)⟩, ⟨(3/16), (7/32)⟩, strip225From32.certified 2 (by decide +kernel)⟩

def strip225Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(15/56), (2010154575649291/7500000000000000)⟩, ⟨(1/8), (3/16)⟩, strip225From32.certified 3 (by decide +kernel)⟩

def strip225Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(15/56), (901/3360)⟩, ⟨(3/16), (7/32)⟩, strip225From32.certified 4 (by decide +kernel)⟩

def strip225Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(901/3360), (451/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip225From32.certified 5 (by decide +kernel)⟩

def strip225Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(15/56), (451/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip225From32.certified 6 (by decide +kernel)⟩

def strip225Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(451/1680), (43/160)⟩, ⟨(-13/16), (-25/32)⟩, strip225From32.certified 7 (by decide +kernel)⟩

def strip225Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(43/160), (113/420)⟩, ⟨(-13/16), (-25/32)⟩, strip225From32.certified 8 (by decide +kernel)⟩

def strip225Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(451/1680), (113/420)⟩, ⟨(-25/32), (-3/4)⟩, strip225From32.certified 9 (by decide +kernel)⟩

def strip225Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From32.certified 10 (by decide +kernel)⟩

def strip225Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From32.certified 11 (by decide +kernel)⟩

def strip225Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(15/56), (2010154575649291/7500000000000000)⟩, ⟨(1/8), (3/16)⟩, strip225From32.certified 12 (by decide +kernel)⟩

def strip225Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(15/56), (901/3360)⟩, ⟨(3/16), (13/64)⟩, strip225From32.certified 13 (by decide +kernel)⟩

def strip225Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(15/56), (901/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip225From32.certified 14 (by decide +kernel)⟩

def strip225Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(901/3360), (451/1680)⟩, ⟨(3/16), (13/64)⟩, strip225From32.certified 15 (by decide +kernel)⟩

def strip225Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(901/3360), (451/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip225From48.certified 0 (by decide +kernel)⟩

def strip225Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(15/56), (451/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip225From48.certified 1 (by decide +kernel)⟩

def strip225Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(451/1680), (43/160)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 2 (by decide +kernel)⟩

def strip225Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(451/1680), (43/160)⟩, ⟨(-51/64), (-25/32)⟩, strip225From48.certified 3 (by decide +kernel)⟩

def strip225Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(43/160), (113/420)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 4 (by decide +kernel)⟩

def strip225Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(43/160), (113/420)⟩, ⟨(-51/64), (-25/32)⟩, strip225From48.certified 5 (by decide +kernel)⟩

def strip225Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(451/1680), (113/420)⟩, ⟨(-25/32), (-3/4)⟩, strip225From48.certified 6 (by decide +kernel)⟩

def strip225Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From48.certified 7 (by decide +kernel)⟩

def strip225Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From48.certified 8 (by decide +kernel)⟩

def strip225Box0 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-8663/5000), (-80761/100000)⟩, (12087/50000), (10667/12500), (59513/100000), (4419/5000), (12087/50000), (15337/100000), (2347727997639157941539727506768508605105017411/1760432342135406812231101754149550673750000000), ⟨(4428427417/10000000000), (4612775713/10000000000)⟩, ⟨(-39960476001719/50000000000000), (-357644226624337/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (66965992000573/250000000000000)⟩, [strip225Cell0, strip225Cell1, strip225Cell3, strip225Cell4, strip225Cell5, strip225Cell6]⟩,
    ⟨⟨(66965992000573/250000000000000), (451/1680)⟩, [strip225Cell1, strip225Cell3, strip225Cell4, strip225Cell5, strip225Cell6]⟩,
    ⟨⟨(451/1680), (113/420)⟩, [strip225Cell2, strip225Cell3, strip225Cell4, strip225Cell5, strip225Cell6]⟩]⟩

theorem strip225Box0_checked : strip225Box0.check 15 = true := by decide +kernel

def strip225Box1 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (21993/100000), (87/100), (13371/25000), (40469/50000), (21993/100000), (6531/50000), (2694281711794774122715321530090195930763024412699398670351969/2023324006433585854192846788011070380627421794675625000000000), ⟨(4428427417/10000000000), (114924703/250000000)⟩, ⟨(-9911221311423/12500000000000), (-357644226624337/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell7, strip225Cell8, strip225Cell9]⟩]⟩

theorem strip225Box1_checked : strip225Box1.check 15 = true := by decide +kernel

def strip225Box2 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-40381/50000), (7551/20000)⟩, (12087/50000), (10667/12500), (58369/100000), (84949/100000), (12087/50000), (3049/20000), (2347727997639157941539727506768508605105017411/1760432342135406812231101754149550673750000000), ⟨(4428427417/10000000000), (4612775713/10000000000)⟩, ⟨(-186268496066653/500000000000000), (34831069408863/200000000000000)⟩⟩,
   [⟨⟨(15/56), (901/3360)⟩, [strip225Cell10, strip225Cell11, strip225Cell13, strip225Cell14, strip225Cell15, strip225Cell19]⟩,
    ⟨⟨(901/3360), (451/1680)⟩, [strip225Cell10, strip225Cell11, strip225Cell13, strip225Cell14, strip225Cell15, strip225Cell20]⟩,
    ⟨⟨(451/1680), (43/160)⟩, [strip225Cell10, strip225Cell12, strip225Cell13, strip225Cell14, strip225Cell16, strip225Cell17, strip225Cell21]⟩,
    ⟨⟨(43/160), (113/420)⟩, [strip225Cell10, strip225Cell12, strip225Cell13, strip225Cell14, strip225Cell16, strip225Cell18, strip225Cell22]⟩]⟩

theorem strip225Box2_checked : strip225Box2.check 15 = true := by decide +kernel

def strip225Box3 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-40381/50000), (7551/20000)⟩, (10777/50000), (10893/12500), (52423/100000), (7719/10000), (10777/50000), (13119/100000), (2902109278287778041930208872393801438599990213049801125363/2170867220895904531390456047190124196068855889075000000000), ⟨(4428427417/10000000000), (2296901887/5000000000)⟩, ⟨(-92751195098947/250000000000000), (17343906148737/100000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell23, strip225Cell24, strip225Cell25, strip225Cell26, strip225Cell27]⟩]⟩

theorem strip225Box3_checked : strip225Box3.check 15 = true := by decide +kernel

def strip225Box4 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-40381/50000), (7551/20000)⟩, (2393/10000), (86321/100000), (11429/25000), (15729/20000), (2393/10000), (111/800), (12961/9600), ⟨(4428427417/10000000000), (4611012157/10000000000)⟩, ⟨(-186197281911817/500000000000000), (34817752797507/200000000000000)⟩⟩,
   [⟨⟨(15/56), (451/1680)⟩, [strip225Cell28, strip225Cell29, strip225Cell30, strip225Cell31, strip225Cell32, strip225Cell33]⟩,
    ⟨⟨(451/1680), (113/420)⟩, [strip225Cell28, strip225Cell29, strip225Cell30, strip225Cell31, strip225Cell32, strip225Cell34]⟩]⟩

theorem strip225Box4_checked : strip225Box4.check 15 = true := by decide +kernel

def strip225Box5 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(18877/50000), (15627/10000)⟩, (12087/50000), (10667/12500), (59261/100000), (87731/100000), (12087/50000), (3831/25000), (2347727997639157941539727506768508605105017411/1760432342135406812231101754149550673750000000), ⟨(4428427417/10000000000), (4612775713/10000000000)⟩, ⟨(83595424350709/500000000000000), (72083846067051/100000000000000)⟩⟩,
   [⟨⟨(15/56), (2010154575649291/7500000000000000)⟩, [strip225Cell35, strip225Cell36, strip225Cell38, strip225Cell42, strip225Cell43]⟩,
    ⟨⟨(2010154575649291/7500000000000000), (901/3360)⟩, [strip225Cell36, strip225Cell38, strip225Cell42, strip225Cell43]⟩,
    ⟨⟨(901/3360), (451/1680)⟩, [strip225Cell37, strip225Cell38, strip225Cell42, strip225Cell43]⟩,
    ⟨⟨(451/1680), (43/160)⟩, [strip225Cell39, strip225Cell41, strip225Cell42, strip225Cell43]⟩,
    ⟨⟨(43/160), (113/420)⟩, [strip225Cell40, strip225Cell41, strip225Cell42, strip225Cell43]⟩]⟩

theorem strip225Box5_checked : strip225Box5.check 15 = true := by decide +kernel

def strip225Box6 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(18877/50000), (15627/10000)⟩, (3103/12500), (17011/20000), (54667/100000), (20319/25000), (3103/12500), (14943/100000), (348721598263565894508121155292314811041904124527/262812219848138419304389131050261737429687500000), ⟨(4428427417/10000000000), (4617470423/10000000000)⟩, ⟨(83595424350709/500000000000000), (72157210300221/100000000000000)⟩⟩,
   [⟨⟨(15/56), (2010154575649291/7500000000000000)⟩, [strip225Cell44, strip225Cell45, strip225Cell46, strip225Cell49, strip225Cell55, strip225Cell56]⟩,
    ⟨⟨(2010154575649291/7500000000000000), (901/3360)⟩, [strip225Cell45, strip225Cell46, strip225Cell49, strip225Cell55, strip225Cell56]⟩,
    ⟨⟨(901/3360), (451/1680)⟩, [strip225Cell47, strip225Cell48, strip225Cell49, strip225Cell55, strip225Cell56]⟩,
    ⟨⟨(451/1680), (43/160)⟩, [strip225Cell50, strip225Cell51, strip225Cell54, strip225Cell55, strip225Cell56]⟩,
    ⟨⟨(43/160), (113/420)⟩, [strip225Cell52, strip225Cell53, strip225Cell54, strip225Cell55, strip225Cell56]⟩]⟩

theorem strip225Box6_checked : strip225Box6.check 15 = true := by decide +kernel

def strip225Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip225Box0, strip225Box0_checked⟩,
   ⟨strip225Box1, strip225Box1_checked⟩,
   ⟨strip225Box2, strip225Box2_checked⟩,
   ⟨strip225Box3, strip225Box3_checked⟩,
   ⟨strip225Box4, strip225Box4_checked⟩,
   ⟨strip225Box5, strip225Box5_checked⟩,
   ⟨strip225Box6, strip225Box6_checked⟩]

end Sharp.Step15.CountPlacement
