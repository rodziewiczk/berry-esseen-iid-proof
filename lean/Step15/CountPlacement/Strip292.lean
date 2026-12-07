module

public import Step15.Cover.Strip292

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 0 (by decide +kernel)⟩

def strip292Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 1 (by decide +kernel)⟩

def strip292Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 2 (by decide +kernel)⟩

def strip292Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(73/210), (293/840)⟩, ⟨0, (1/8)⟩, strip292From0.certified 3 (by decide +kernel)⟩

def strip292Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(73/210), (39/112)⟩, ⟨(1/8), (3/16)⟩, strip292From0.certified 4 (by decide +kernel)⟩

def strip292Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(39/112), (293/840)⟩, ⟨(1/8), (3/16)⟩, strip292From0.certified 5 (by decide +kernel)⟩

def strip292Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(73/210), (293/840)⟩, ⟨(3/16), (1/4)⟩, strip292From0.certified 6 (by decide +kernel)⟩

def strip292Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 7 (by decide +kernel)⟩

def strip292Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 8 (by decide +kernel)⟩

def strip292Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(73/210), (293/840)⟩, ⟨0, (1/8)⟩, strip292From0.certified 9 (by decide +kernel)⟩

def strip292Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(73/210), (39/112)⟩, ⟨(1/8), (3/16)⟩, strip292From0.certified 10 (by decide +kernel)⟩

def strip292Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(39/112), (293/840)⟩, ⟨(1/8), (3/16)⟩, strip292From0.certified 11 (by decide +kernel)⟩

def strip292Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(73/210), (293/840)⟩, ⟨(3/16), (1/4)⟩, strip292From0.certified 12 (by decide +kernel)⟩

def strip292Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 13 (by decide +kernel)⟩

def strip292Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 14 (by decide +kernel)⟩

def strip292Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(73/210), (293/840)⟩, ⟨0, (1/4)⟩, strip292From0.certified 15 (by decide +kernel)⟩

def strip292Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From16.certified 0 (by decide +kernel)⟩

def strip292Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(73/210), (293/840)⟩, ⟨0, (1/2)⟩, strip292From16.certified 1 (by decide +kernel)⟩

def strip292Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From16.certified 2 (by decide +kernel)⟩

def strip292Box0 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-76689/50000), (-7727/10000)⟩, (1379/10000), (90673/100000), (40991/100000), (61843/100000), (1379/10000), (5649/50000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4861427499/10000000000)⟩, ⟨(-372818013470811/500000000000000), (-36797077809677/100000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell0, strip292Cell1]⟩]⟩

theorem strip292Box0_checked : strip292Box0.check 15 = true := by decide +kernel

def strip292Box1 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (14561/100000), (45041/50000), (20629/50000), (7821/12500), (14561/100000), (6169/50000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4866711141/10000000000)⟩, ⟨(-376055636576211/1000000000000000), (97533757976781/500000000000000)⟩⟩,
   [⟨⟨(73/210), (39/112)⟩, [strip292Cell2, strip292Cell3, strip292Cell4, strip292Cell6, strip292Cell7]⟩,
    ⟨⟨(39/112), (293/840)⟩, [strip292Cell2, strip292Cell3, strip292Cell5, strip292Cell6, strip292Cell7]⟩]⟩

theorem strip292Box1_checked : strip292Box1.check 15 = true := by decide +kernel

def strip292Box2 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (15001/100000), (2247/2500), (20661/50000), (62503/100000), (15001/100000), (1221/10000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4869723879/10000000000)⟩, ⟨(-376288433854209/1000000000000000), (97594136259039/500000000000000)⟩⟩,
   [⟨⟨(73/210), (39/112)⟩, [strip292Cell8, strip292Cell9, strip292Cell10, strip292Cell12, strip292Cell13]⟩,
    ⟨⟨(39/112), (293/840)⟩, [strip292Cell8, strip292Cell9, strip292Cell11, strip292Cell12, strip292Cell13]⟩]⟩

theorem strip292Box2_checked : strip292Box2.check 15 = true := by decide +kernel

def strip292Box3 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (14441/100000), (11277/12500), (1641/4000), (62221/100000), (14441/100000), (6031/50000), (119527/96000), ⟨(4762142851/10000000000), (4865889161/10000000000)⟩, ⟨(-375992121359631/1000000000000000), (97517284675601/500000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell14, strip292Cell15, strip292Cell16]⟩]⟩

theorem strip292Box3_checked : strip292Box3.check 15 = true := by decide +kernel

def strip292Box4 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(40081/100000), (112757/100000)⟩, (304/3125), (93339/100000), (36663/100000), (1433/2500), (304/3125), (8069/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4833495353/10000000000)⟩, ⟨(190871447610931/1000000000000000), (545010435518221/1000000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell17, strip292Cell18]⟩]⟩

theorem strip292Box4_checked : strip292Box4.check 15 = true := by decide +kernel

def strip292Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip292Box0, strip292Box0_checked⟩,
   ⟨strip292Box1, strip292Box1_checked⟩,
   ⟨strip292Box2, strip292Box2_checked⟩,
   ⟨strip292Box3, strip292Box3_checked⟩,
   ⟨strip292Box4, strip292Box4_checked⟩]

end Sharp.Step15.CountPlacement
