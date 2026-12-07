module

public import Step15.Cover.Strip280

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip280Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(1/3), (2506183531347457/7500000000000000)⟩, ⟨(-13/16), (-3/4)⟩, strip280From0.certified 0 (by decide +kernel)⟩

def strip280Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(1/3), (281/840)⟩, ⟨(-3/4), (-1/2)⟩, strip280From0.certified 1 (by decide +kernel)⟩

def strip280Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 2 (by decide +kernel)⟩

def strip280Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), (-1/4)⟩, strip280From0.certified 3 (by decide +kernel)⟩

def strip280Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/4), 0⟩, strip280From0.certified 4 (by decide +kernel)⟩

def strip280Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1/3), (187/560)⟩, ⟨0, (1/16)⟩, strip280From0.certified 5 (by decide +kernel)⟩

def strip280Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(187/560), (281/840)⟩, ⟨0, (1/16)⟩, strip280From0.certified 6 (by decide +kernel)⟩

def strip280Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1/3), (187/560)⟩, ⟨(1/16), (1/8)⟩, strip280From0.certified 7 (by decide +kernel)⟩

def strip280Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(187/560), (281/840)⟩, ⟨(1/16), (1/8)⟩, strip280From0.certified 8 (by decide +kernel)⟩

def strip280Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1/3), (187/560)⟩, ⟨(1/8), (3/16)⟩, strip280From0.certified 9 (by decide +kernel)⟩

def strip280Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(187/560), (281/840)⟩, ⟨(1/8), (3/16)⟩, strip280From0.certified 10 (by decide +kernel)⟩

def strip280Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(1/3), (281/840)⟩, ⟨(-13/16), (-3/4)⟩, strip280From0.certified 11 (by decide +kernel)⟩

def strip280Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1/3), (281/840)⟩, ⟨0, (1/2)⟩, strip280From0.certified 12 (by decide +kernel)⟩

def strip280Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 13 (by decide +kernel)⟩

def strip280Box0 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (8141/50000), (22321/25000), (44073/100000), (66757/100000), (8141/50000), (6293/50000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4831897113/10000000000)⟩, ⟨(-381183531347457/500000000000000), (-36425427314489/100000000000000)⟩⟩,
   [⟨⟨(1/3), (2506183531347457/7500000000000000)⟩, [strip280Cell0, strip280Cell1, strip280Cell2]⟩,
    ⟨⟨(2506183531347457/7500000000000000), (281/840)⟩, [strip280Cell1, strip280Cell2]⟩]⟩

theorem strip280Box0_checked : strip280Box0.check 15 = true := by decide +kernel

def strip280Box1 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (9743/50000), (1743/2000), (23183/50000), (69261/100000), (9743/50000), (15077/100000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (1213487477/2500000000)⟩, ⟨(-93767390835267/250000000000000), (24319502526557/125000000000000)⟩⟩,
   [⟨⟨(1/3), (187/560)⟩, [strip280Cell3, strip280Cell4, strip280Cell5, strip280Cell7, strip280Cell9, strip280Cell11]⟩,
    ⟨⟨(187/560), (281/840)⟩, [strip280Cell3, strip280Cell4, strip280Cell6, strip280Cell8, strip280Cell10, strip280Cell11]⟩]⟩

theorem strip280Box1_checked : strip280Box1.check 15 = true := by decide +kernel

def strip280Box2 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(40081/100000), (122699/100000)⟩, (11881/100000), (18429/20000), (39391/100000), (30887/50000), (11881/100000), (2321/25000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4801440379/10000000000)⟩, ⟨(188943645941767/1000000000000000), (589131933062921/1000000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell12, strip280Cell13]⟩]⟩

theorem strip280Box2_checked : strip280Box2.check 15 = true := by decide +kernel

def strip280Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip280Box0, strip280Box0_checked⟩,
   ⟨strip280Box1, strip280Box1_checked⟩,
   ⟨strip280Box2, strip280Box2_checked⟩]

end Sharp.Step15.CountPlacement
