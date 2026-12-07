module

public import Step15.Cover.Strip284

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip284Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(71/210), (19/56)⟩, ⟨(-3/4), (-1/2)⟩, strip284From0.certified 0 (by decide +kernel)⟩

def strip284Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From0.certified 1 (by decide +kernel)⟩

def strip284Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(71/210), (19/56)⟩, ⟨(-1/2), (-1/4)⟩, strip284From0.certified 2 (by decide +kernel)⟩

def strip284Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(71/210), (19/56)⟩, ⟨(-1/4), 0⟩, strip284From0.certified 3 (by decide +kernel)⟩

def strip284Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(71/210), (569/1680)⟩, ⟨0, (1/16)⟩, strip284From0.certified 4 (by decide +kernel)⟩

def strip284Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(569/1680), (19/56)⟩, ⟨0, (1/16)⟩, strip284From0.certified 5 (by decide +kernel)⟩

def strip284Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(71/210), (569/1680)⟩, ⟨(1/16), (3/32)⟩, strip284From0.certified 6 (by decide +kernel)⟩

def strip284Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(71/210), (379/1120)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 7 (by decide +kernel)⟩

def strip284Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(379/1120), (569/1680)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 8 (by decide +kernel)⟩

def strip284Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(1/16), (3/32)⟩, strip284From0.certified 9 (by decide +kernel)⟩

def strip284Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1139/3360), (19/56)⟩, ⟨(1/16), (3/32)⟩, strip284From0.certified 10 (by decide +kernel)⟩

def strip284Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 11 (by decide +kernel)⟩

def strip284Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1139/3360), (19/56)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 12 (by decide +kernel)⟩

def strip284Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(71/210), (379/1120)⟩, ⟨(1/8), (5/32)⟩, strip284From0.certified 13 (by decide +kernel)⟩

def strip284Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(379/1120), (569/1680)⟩, ⟨(1/8), (5/32)⟩, strip284From0.certified 14 (by decide +kernel)⟩

def strip284Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(71/210), (379/1120)⟩, ⟨(5/32), (3/16)⟩, strip284From0.certified 15 (by decide +kernel)⟩

def strip284Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(379/1120), (569/1680)⟩, ⟨(5/32), (3/16)⟩, strip284From16.certified 0 (by decide +kernel)⟩

def strip284Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(1/8), (5/32)⟩, strip284From16.certified 1 (by decide +kernel)⟩

def strip284Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1139/3360), (19/56)⟩, ⟨(1/8), (5/32)⟩, strip284From16.certified 2 (by decide +kernel)⟩

def strip284Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(5/32), (3/16)⟩, strip284From16.certified 3 (by decide +kernel)⟩

def strip284Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1139/3360), (19/56)⟩, ⟨(5/32), (3/16)⟩, strip284From16.certified 4 (by decide +kernel)⟩

def strip284Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(71/210), (19/56)⟩, ⟨(-13/16), (-3/4)⟩, strip284From16.certified 5 (by decide +kernel)⟩

def strip284Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(71/210), (19/56)⟩, ⟨(-3/4), (-1/2)⟩, strip284From16.certified 6 (by decide +kernel)⟩

def strip284Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(71/210), (19/56)⟩, ⟨0, (1/2)⟩, strip284From16.certified 7 (by decide +kernel)⟩

def strip284Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From16.certified 8 (by decide +kernel)⟩

def strip284Box0 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (15807/100000), (44751/50000), (5417/12500), (65523/100000), (15807/100000), (12457/100000), (46605846979/40000000000), ⟨(2365305731/5000000000), (96893533/200000000)⟩, ⟨(-7643833924837/10000000000000), (-18276717383437/50000000000000)⟩⟩,
   [⟨⟨(71/210), (19/56)⟩, [strip284Cell0, strip284Cell1]⟩]⟩

theorem strip284Box0_checked : strip284Box0.check 15 = true := by decide +kernel

def strip284Box1 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-77271/100000), (20041/50000)⟩, (9341/50000), (17521/20000), (45363/100000), (6777/10000), (9341/50000), (14707/100000), (46605846979/40000000000), ⟨(2365305731/5000000000), (608052199/1250000000)⟩, ⟨(-46984801468929/125000000000000), (12185974120159/62500000000000)⟩⟩,
   [⟨⟨(71/210), (379/1120)⟩, [strip284Cell2, strip284Cell3, strip284Cell4, strip284Cell6, strip284Cell7, strip284Cell13, strip284Cell15, strip284Cell21, strip284Cell22]⟩,
    ⟨⟨(379/1120), (569/1680)⟩, [strip284Cell2, strip284Cell3, strip284Cell4, strip284Cell6, strip284Cell8, strip284Cell14, strip284Cell16, strip284Cell21, strip284Cell22]⟩,
    ⟨⟨(569/1680), (1139/3360)⟩, [strip284Cell2, strip284Cell3, strip284Cell5, strip284Cell9, strip284Cell11, strip284Cell17, strip284Cell19, strip284Cell21, strip284Cell22]⟩,
    ⟨⟨(1139/3360), (19/56)⟩, [strip284Cell2, strip284Cell3, strip284Cell5, strip284Cell10, strip284Cell12, strip284Cell18, strip284Cell20, strip284Cell21, strip284Cell22]⟩]⟩

theorem strip284Box1_checked : strip284Box1.check 15 = true := by decide +kernel

def strip284Box2 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(40081/100000), (5951/5000)⟩, (5531/50000), (46299/50000), (38301/100000), (30063/50000), (5531/50000), (8827/100000), (46605846979/40000000000), ⟨(2365305731/5000000000), (4811918381/10000000000)⟩, ⟨(94803819004211/500000000000000), (28635726285331/50000000000000)⟩⟩,
   [⟨⟨(71/210), (19/56)⟩, [strip284Cell23, strip284Cell24]⟩]⟩

theorem strip284Box2_checked : strip284Box2.check 15 = true := by decide +kernel

def strip284Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip284Box0, strip284Box0_checked⟩,
   ⟨strip284Box1, strip284Box1_checked⟩,
   ⟨strip284Box2, strip284Box2_checked⟩]

end Sharp.Step15.CountPlacement
