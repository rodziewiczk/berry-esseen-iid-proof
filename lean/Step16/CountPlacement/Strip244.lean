module

public import Step16.Cover.Strip244

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 0 (by decide +kernel)⟩

def strip244Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 1 (by decide +kernel)⟩

def strip244Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(61/210), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From0.certified 2 (by decide +kernel)⟩

def strip244Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From0.certified 3 (by decide +kernel)⟩

def strip244Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From0.certified 4 (by decide +kernel)⟩

def strip244Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 5 (by decide +kernel)⟩

def strip244Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(61/210), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 6 (by decide +kernel)⟩

def strip244Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(61/210), (163/560)⟩, ⟨(1/8), (5/32)⟩, strip244From0.certified 7 (by decide +kernel)⟩

def strip244Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(61/210), (163/560)⟩, ⟨(5/32), (3/16)⟩, strip244From0.certified 8 (by decide +kernel)⟩

def strip244Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(163/560), (7/24)⟩, ⟨(1/8), (3/16)⟩, strip244From0.certified 9 (by decide +kernel)⟩

def strip244Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(61/210), (163/560)⟩, ⟨(-13/16), (-3/4)⟩, strip244From0.certified 10 (by decide +kernel)⟩

def strip244Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(163/560), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From0.certified 11 (by decide +kernel)⟩

def strip244Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From0.certified 12 (by decide +kernel)⟩

def strip244Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(61/210), (1161951875922271/4000000000000000)⟩, ⟨(-47/64), (-23/32)⟩, strip244From0.certified 13 (by decide +kernel)⟩

def strip244Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(61/210), (977/3360)⟩, ⟨(-23/32), (-11/16)⟩, strip244From0.certified 14 (by decide +kernel)⟩

def strip244Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(977/3360), (163/560)⟩, ⟨(-23/32), (-11/16)⟩, strip244From0.certified 15 (by decide +kernel)⟩

def strip244Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(163/560), (979/3360)⟩, ⟨(-23/32), (-11/16)⟩, strip244From16.certified 0 (by decide +kernel)⟩

def strip244Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(979/3360), (7/24)⟩, ⟨(-23/32), (-11/16)⟩, strip244From16.certified 1 (by decide +kernel)⟩

def strip244Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(61/210), (163/560)⟩, ⟨(-11/16), (-5/8)⟩, strip244From16.certified 2 (by decide +kernel)⟩

def strip244Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(163/560), (7/24)⟩, ⟨(-11/16), (-5/8)⟩, strip244From16.certified 3 (by decide +kernel)⟩

def strip244Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(61/210), (7/24)⟩, ⟨(-5/8), (-1/2)⟩, strip244From16.certified 4 (by decide +kernel)⟩

def strip244Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), (-3/8)⟩, strip244From16.certified 5 (by decide +kernel)⟩

def strip244Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/8), (-5/16)⟩, strip244From16.certified 6 (by decide +kernel)⟩

def strip244Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(61/210), (7/24)⟩, ⟨(-5/16), (-1/4)⟩, strip244From16.certified 7 (by decide +kernel)⟩

def strip244Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/4), 0⟩, strip244From16.certified 8 (by decide +kernel)⟩

def strip244Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/4), 0⟩, strip244From16.certified 9 (by decide +kernel)⟩

def strip244Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/2)⟩, strip244From16.certified 10 (by decide +kernel)⟩

def strip244Box0 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-33639/20000), (-77781/100000)⟩, (3409/20000), (90251/100000), (47063/100000), (36643/50000), (3409/20000), (719/6250), (14617946394836587051043071910997203556567347711686324360783187/11404675368070680321343263283362619701273522523732980000000000), ⟨(4539821287/10000000000), (23305061/50000000)⟩, ⟨(-783958946979/1000000000000), (-353111839524147/1000000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell0, strip244Cell1, strip244Cell2, strip244Cell3, strip244Cell4]⟩]⟩

theorem strip244Box0_checked : strip244Box0.check 16 = true := by decide +kernel

def strip244Box1 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-33443/20000), (-77781/100000)⟩, (18847/100000), (89301/100000), (12101/25000), (9317/12500), (18847/100000), (2439/20000), (17954543462133906173881134373182747701741404843155490279618859/14077208460759719941859851867712361703040650893655760000000000), ⟨(4539821287/10000000000), (934615637/2000000000)⟩, ⟨(-31256350748191/40000000000000), (-353111839524147/1000000000000000)⟩⟩,
   [⟨⟨(61/210), (163/560)⟩, [strip244Cell5, strip244Cell6, strip244Cell7, strip244Cell8, strip244Cell10, strip244Cell12]⟩,
    ⟨⟨(163/560), (7/24)⟩, [strip244Cell5, strip244Cell6, strip244Cell9, strip244Cell11, strip244Cell12]⟩]⟩

theorem strip244Box1_checked : strip244Box1.check 16 = true := by decide +kernel

def strip244Box2 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-38891/50000), (17883/50000)⟩, (12393/50000), (10691/12500), (10753/20000), (39473/50000), (12393/50000), (16523/100000), (766849741751027640861310688518685458128973240107757674684371/603760347419539700711624478360897864055707313972800000000000), ⟨(4539821287/10000000000), (2356313181/5000000000)⟩, ⟨(-91639375922271/250000000000000), (42137948615823/250000000000000)⟩⟩,
   [⟨⟨(61/210), (1161951875922271/4000000000000000)⟩, [strip244Cell13, strip244Cell14, strip244Cell18, strip244Cell20, strip244Cell21, strip244Cell22, strip244Cell23, strip244Cell24]⟩,
    ⟨⟨(1161951875922271/4000000000000000), (977/3360)⟩, [strip244Cell14, strip244Cell18, strip244Cell20, strip244Cell21, strip244Cell22, strip244Cell23, strip244Cell24]⟩,
    ⟨⟨(977/3360), (163/560)⟩, [strip244Cell15, strip244Cell18, strip244Cell20, strip244Cell21, strip244Cell22, strip244Cell23, strip244Cell24]⟩,
    ⟨⟨(163/560), (979/3360)⟩, [strip244Cell16, strip244Cell19, strip244Cell20, strip244Cell21, strip244Cell22, strip244Cell23, strip244Cell24]⟩,
    ⟨⟨(979/3360), (7/24)⟩, [strip244Cell17, strip244Cell19, strip244Cell20, strip244Cell21, strip244Cell22, strip244Cell23, strip244Cell24]⟩]⟩

theorem strip244Box2_checked : strip244Box2.check 16 = true := by decide +kernel

def strip244Box3 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(7153/20000), (4666/3125)⟩, (19957/100000), (88629/100000), (12379/25000), (75453/100000), (19957/100000), (12981/100000), (113199720286324715568529717147761975062878615490377010609977/88829590632668896297785162921570597990060560570580000000000), ⟨(4539821287/10000000000), (4680495137/10000000000)⟩, ⟨(32473341665911/200000000000000), (10919595154621/15625000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell25, strip244Cell26]⟩]⟩

theorem strip244Box3_checked : strip244Box3.check 16 = true := by decide +kernel

def strip244Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip244Box0, strip244Box0_checked⟩,
   ⟨strip244Box1, strip244Box1_checked⟩,
   ⟨strip244Box2, strip244Box2_checked⟩,
   ⟨strip244Box3, strip244Box3_checked⟩]

end Sharp.Step16.CountPlacement
