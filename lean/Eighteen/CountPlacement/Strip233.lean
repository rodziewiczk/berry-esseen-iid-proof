module

public import Eighteen.Cover.Strip233

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(233/840), (467/1680)⟩, ⟨(1/8), (3/16)⟩, strip233From0.certified 0 (by decide +kernel)⟩

def strip233Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(467/1680), (39/140)⟩, ⟨(1/8), (3/16)⟩, strip233From0.certified 1 (by decide +kernel)⟩

def strip233Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(233/840), (311/1120)⟩, ⟨(3/16), (13/64)⟩, strip233From0.certified 2 (by decide +kernel)⟩

def strip233Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(233/840), (373/1344)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 3 (by decide +kernel)⟩

def strip233Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(373/1344), (311/1120)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 4 (by decide +kernel)⟩

def strip233Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(311/1120), (467/1680)⟩, ⟨(3/16), (13/64)⟩, strip233From0.certified 5 (by decide +kernel)⟩

def strip233Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(311/1120), (1867/6720)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 6 (by decide +kernel)⟩

def strip233Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(1867/6720), (467/1680)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 7 (by decide +kernel)⟩

def strip233Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(233/840), (311/1120)⟩, ⟨(-25/32), (-3/4)⟩, strip233From0.certified 8 (by decide +kernel)⟩

def strip233Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(311/1120), (467/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip233From0.certified 9 (by decide +kernel)⟩

def strip233Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(467/1680), (187/672)⟩, ⟨(3/16), (13/64)⟩, strip233From0.certified 10 (by decide +kernel)⟩

def strip233Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(467/1680), (89/320)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 11 (by decide +kernel)⟩

def strip233Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(89/320), (187/672)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 12 (by decide +kernel)⟩

def strip233Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(187/672), (39/140)⟩, ⟨(3/16), (13/64)⟩, strip233From0.certified 13 (by decide +kernel)⟩

def strip233Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(187/672), (1871/6720)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 14 (by decide +kernel)⟩

def strip233Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(1871/6720), (39/140)⟩, ⟨(13/64), (7/32)⟩, strip233From0.certified 15 (by decide +kernel)⟩

def strip233Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(467/1680), (187/672)⟩, ⟨(-25/32), (-3/4)⟩, strip233From16.certified 0 (by decide +kernel)⟩

def strip233Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(187/672), (39/140)⟩, ⟨(-25/32), (-3/4)⟩, strip233From16.certified 1 (by decide +kernel)⟩

def strip233Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(233/840), (467/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip233From16.certified 2 (by decide +kernel)⟩

def strip233Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(467/1680), (39/140)⟩, ⟨(-3/4), (-11/16)⟩, strip233From16.certified 3 (by decide +kernel)⟩

def strip233Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(233/840), (39/140)⟩, ⟨(-11/16), (-5/8)⟩, strip233From16.certified 4 (by decide +kernel)⟩

def strip233Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(233/840), (39/140)⟩, ⟨(-5/8), (-1/2)⟩, strip233From16.certified 5 (by decide +kernel)⟩

def strip233Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), (-3/8)⟩, strip233From16.certified 6 (by decide +kernel)⟩

def strip233Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From16.certified 7 (by decide +kernel)⟩

def strip233Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(233/840), (467/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip233From16.certified 8 (by decide +kernel)⟩

def strip233Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(467/1680), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From16.certified 9 (by decide +kernel)⟩

def strip233Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(233/840), (39/140)⟩, ⟨(-5/16), (-1/4)⟩, strip233From16.certified 10 (by decide +kernel)⟩

def strip233Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From16.certified 11 (by decide +kernel)⟩

def strip233Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(233/840), (39/140)⟩, ⟨0, (1/8)⟩, strip233From16.certified 12 (by decide +kernel)⟩

def strip233Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(233/840), (467/1680)⟩, ⟨(1/8), (3/16)⟩, strip233From16.certified 13 (by decide +kernel)⟩

def strip233Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(467/1680), (39/140)⟩, ⟨(1/8), (5/32)⟩, strip233From16.certified 14 (by decide +kernel)⟩

def strip233Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(333836687680793/1200000000000000), (39/140)⟩, ⟨(5/32), (3/16)⟩, strip233From16.certified 15 (by decide +kernel)⟩

def strip233Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(233/840), (467/1680)⟩, ⟨(1/8), (3/16)⟩, strip233From32.certified 0 (by decide +kernel)⟩

def strip233Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(467/1680), (39/140)⟩, ⟨(1/8), (3/16)⟩, strip233From32.certified 1 (by decide +kernel)⟩

def strip233Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(233/840), (311/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip233From32.certified 2 (by decide +kernel)⟩

def strip233Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(311/1120), (467/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip233From32.certified 3 (by decide +kernel)⟩

def strip233Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(233/840), (467/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip233From32.certified 4 (by decide +kernel)⟩

def strip233Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(467/1680), (187/672)⟩, ⟨(-13/16), (-25/32)⟩, strip233From32.certified 5 (by decide +kernel)⟩

def strip233Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(187/672), (39/140)⟩, ⟨(-13/16), (-25/32)⟩, strip233From32.certified 6 (by decide +kernel)⟩

def strip233Cell39 : CountRectangle :=
  ⟨39, 6, ⟨(467/1680), (39/140)⟩, ⟨(-25/32), (-3/4)⟩, strip233From32.certified 7 (by decide +kernel)⟩

def strip233Cell40 : CountRectangle :=
  ⟨40, 6, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From32.certified 8 (by decide +kernel)⟩

def strip233Cell41 : CountRectangle :=
  ⟨41, 6, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From32.certified 9 (by decide +kernel)⟩

def strip233Box0 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-184683/100000), (-38143/50000)⟩, (23823/100000), (88223/100000), (25879/50000), (38959/50000), (23823/100000), (1809/12500), (72544030176220892742648260585139802581422295570590827220017823/55514497920205624433048135312918041565470845054582960000000000), ⟨(895412217/2000000000), (4628221989/10000000000)⟩, ⟨(-854753921594487/1000000000000000), (-34153708193031/100000000000000)⟩⟩,
   [⟨⟨(233/840), (373/1344)⟩, [strip233Cell0, strip233Cell2, strip233Cell3, strip233Cell8, strip233Cell18, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(373/1344), (311/1120)⟩, [strip233Cell0, strip233Cell2, strip233Cell4, strip233Cell8, strip233Cell18, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(311/1120), (1867/6720)⟩, [strip233Cell0, strip233Cell5, strip233Cell6, strip233Cell9, strip233Cell18, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(1867/6720), (467/1680)⟩, [strip233Cell0, strip233Cell5, strip233Cell7, strip233Cell9, strip233Cell18, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(467/1680), (89/320)⟩, [strip233Cell1, strip233Cell10, strip233Cell11, strip233Cell16, strip233Cell19, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(89/320), (187/672)⟩, [strip233Cell1, strip233Cell10, strip233Cell12, strip233Cell16, strip233Cell19, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(187/672), (1871/6720)⟩, [strip233Cell1, strip233Cell13, strip233Cell14, strip233Cell17, strip233Cell19, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩,
    ⟨⟨(1871/6720), (39/140)⟩, [strip233Cell1, strip233Cell13, strip233Cell15, strip233Cell17, strip233Cell19, strip233Cell20, strip233Cell21, strip233Cell22, strip233Cell23]⟩]⟩

theorem strip233Box0_checked : strip233Box0.check 18 = true := by decide +kernel

def strip233Box1 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-76287/100000), (32111/100000)⟩, (24253/100000), (43989/50000), (51111/100000), (15163/20000), (24253/100000), (459/3125), (496779086008247864371374970050158835543455949182095412731607/380305152250107088485110376268995867348908431821515000000000), ⟨(895412217/2000000000), (926160411/2000000000)⟩, ⟨(-70653999273957/200000000000000), (29739936957621/200000000000000)⟩⟩,
   [⟨⟨(233/840), (467/1680)⟩, [strip233Cell24, strip233Cell26, strip233Cell27, strip233Cell28, strip233Cell29]⟩,
    ⟨⟨(467/1680), (333836687680793/1200000000000000)⟩, [strip233Cell25, strip233Cell26, strip233Cell27, strip233Cell28, strip233Cell30]⟩,
    ⟨⟨(333836687680793/1200000000000000), (39/140)⟩, [strip233Cell25, strip233Cell26, strip233Cell27, strip233Cell28, strip233Cell30, strip233Cell31]⟩]⟩

theorem strip233Box1_checked : strip233Box1.check 18 = true := by decide +kernel

def strip233Box2 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(3211/10000), (140507/100000)⟩, (4671/20000), (88501/100000), (27353/50000), (10003/12500), (4671/20000), (1789/12500), (2631596968398163728859087079819149397091709989371/2020268512002480648196914661579534911295000000000), ⟨(895412217/2000000000), (2312706141/5000000000)⟩, ⟨(2875168628787/20000000000000), (324951401753487/500000000000000)⟩⟩,
   [⟨⟨(233/840), (311/1120)⟩, [strip233Cell32, strip233Cell34, strip233Cell36, strip233Cell40, strip233Cell41]⟩,
    ⟨⟨(311/1120), (467/1680)⟩, [strip233Cell32, strip233Cell35, strip233Cell36, strip233Cell40, strip233Cell41]⟩,
    ⟨⟨(467/1680), (187/672)⟩, [strip233Cell33, strip233Cell37, strip233Cell39, strip233Cell40, strip233Cell41]⟩,
    ⟨⟨(187/672), (39/140)⟩, [strip233Cell33, strip233Cell38, strip233Cell39, strip233Cell40, strip233Cell41]⟩]⟩

theorem strip233Box2_checked : strip233Box2.check 18 = true := by decide +kernel

def strip233Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip233Box0, strip233Box0_checked⟩,
   ⟨strip233Box1, strip233Box1_checked⟩,
   ⟨strip233Box2, strip233Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
