module

public import Step16.Cover.Strip280

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip280Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 0 (by decide +kernel)⟩

def strip280Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 1 (by decide +kernel)⟩

def strip280Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(1/3), (281/840)⟩, ⟨0, (1/8)⟩, strip280From0.certified 2 (by decide +kernel)⟩

def strip280Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1/3), (281/840)⟩, ⟨(1/8), (3/16)⟩, strip280From0.certified 3 (by decide +kernel)⟩

def strip280Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1/3), (281/840)⟩, ⟨(3/16), (1/4)⟩, strip280From0.certified 4 (by decide +kernel)⟩

def strip280Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1/3), (281/840)⟩, ⟨(1/4), (1/2)⟩, strip280From0.certified 5 (by decide +kernel)⟩

def strip280Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 6 (by decide +kernel)⟩

def strip280Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 7 (by decide +kernel)⟩

def strip280Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1/3), (281/840)⟩, ⟨0, (1/8)⟩, strip280From0.certified 8 (by decide +kernel)⟩

def strip280Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1/3), (1121/3360)⟩, ⟨(1/8), (5/32)⟩, strip280From0.certified 9 (by decide +kernel)⟩

def strip280Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1121/3360), (187/560)⟩, ⟨(1/8), (5/32)⟩, strip280From0.certified 10 (by decide +kernel)⟩

def strip280Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(1/3), (1121/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip280From0.certified 11 (by decide +kernel)⟩

def strip280Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(1121/3360), (187/560)⟩, ⟨(-27/32), (-13/16)⟩, strip280From0.certified 12 (by decide +kernel)⟩

def strip280Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(187/560), (1123/3360)⟩, ⟨(1/8), (5/32)⟩, strip280From0.certified 13 (by decide +kernel)⟩

def strip280Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1123/3360), (281/840)⟩, ⟨(1/8), (5/32)⟩, strip280From0.certified 14 (by decide +kernel)⟩

def strip280Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(187/560), (1123/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip280From0.certified 15 (by decide +kernel)⟩

def strip280Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(1123/3360), (281/840)⟩, ⟨(-27/32), (-13/16)⟩, strip280From16.certified 0 (by decide +kernel)⟩

def strip280Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(1/3), (281/840)⟩, ⟨(-13/16), (-3/4)⟩, strip280From16.certified 1 (by decide +kernel)⟩

def strip280Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(1/3), (281/840)⟩, ⟨(-3/4), (-1/2)⟩, strip280From16.certified 2 (by decide +kernel)⟩

def strip280Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From16.certified 3 (by decide +kernel)⟩

def strip280Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From16.certified 4 (by decide +kernel)⟩

def strip280Box0 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-152917/100000), (-19149/25000)⟩, (2621/20000), (91881/100000), (19891/50000), (15477/25000), (2621/20000), (10217/100000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4804250779/10000000000)⟩, ⟨(-734651616372343/1000000000000000), (-90269251668843/250000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell0]⟩]⟩

theorem strip280Box0_checked : strip280Box0.check 16 = true := by decide +kernel

def strip280Box1 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-76597/100000), (9139/25000)⟩, (14577/100000), (90913/100000), (2537/6250), (63/100), (14577/100000), (11661/100000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (481381611/1000000000)⟩, ⟨(-36872387257767/100000000000000), (4399346542929/25000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell1, strip280Cell2, strip280Cell3, strip280Cell4, strip280Cell5, strip280Cell6]⟩]⟩

theorem strip280Box1_checked : strip280Box1.check 16 = true := by decide +kernel

def strip280Box2 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-76597/100000), (9139/25000)⟩, (15917/100000), (90133/100000), (10409/25000), (31931/50000), (15917/100000), (3079/25000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (301406699/625000000)⟩, ⟨(-23086848923303/62500000000000), (2754555822161/15625000000000)⟩⟩,
   [⟨⟨(1/3), (1121/3360)⟩, [strip280Cell7, strip280Cell8, strip280Cell9, strip280Cell11, strip280Cell17, strip280Cell18, strip280Cell19]⟩,
    ⟨⟨(1121/3360), (187/560)⟩, [strip280Cell7, strip280Cell8, strip280Cell10, strip280Cell12, strip280Cell17, strip280Cell18, strip280Cell19]⟩,
    ⟨⟨(187/560), (1123/3360)⟩, [strip280Cell7, strip280Cell8, strip280Cell13, strip280Cell15, strip280Cell17, strip280Cell18, strip280Cell19]⟩,
    ⟨⟨(1123/3360), (281/840)⟩, [strip280Cell7, strip280Cell8, strip280Cell14, strip280Cell16, strip280Cell17, strip280Cell18, strip280Cell19]⟩]⟩

theorem strip280Box2_checked : strip280Box2.check 16 = true := by decide +kernel

def strip280Box3 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(7311/20000), (28729/25000)⟩, (10177/100000), (93617/100000), (18291/50000), (58757/100000), (10177/100000), (321/4000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4785167243/10000000000)⟩, ⟨(34464384508377/200000000000000), (137473069724147/250000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell20]⟩]⟩

theorem strip280Box3_checked : strip280Box3.check 16 = true := by decide +kernel

def strip280Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip280Box0, strip280Box0_checked⟩,
   ⟨strip280Box1, strip280Box1_checked⟩,
   ⟨strip280Box2, strip280Box2_checked⟩,
   ⟨strip280Box3, strip280Box3_checked⟩]

end Sharp.Step16.CountPlacement
