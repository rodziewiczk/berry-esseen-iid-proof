module

public import Step16.Cover.Strip288

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip288Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 0 (by decide +kernel)⟩

def strip288Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(12/35), (289/840)⟩, ⟨0, (1/4)⟩, strip288From0.certified 1 (by decide +kernel)⟩

def strip288Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(12/35), (219750930113943/640000000000000)⟩, ⟨0, (1/8)⟩, strip288From0.certified 2 (by decide +kernel)⟩

def strip288Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(12/35), (1153/3360)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 3 (by decide +kernel)⟩

def strip288Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1153/3360), (577/1680)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 4 (by decide +kernel)⟩

def strip288Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(12/35), (1153/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 5 (by decide +kernel)⟩

def strip288Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(1153/3360), (577/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 6 (by decide +kernel)⟩

def strip288Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(577/1680), (11/32)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 7 (by decide +kernel)⟩

def strip288Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/32), (289/840)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 8 (by decide +kernel)⟩

def strip288Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(577/1680), (11/32)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 9 (by decide +kernel)⟩

def strip288Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(11/32), (289/840)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 10 (by decide +kernel)⟩

def strip288Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(12/35), (289/840)⟩, ⟨(-13/16), (-3/4)⟩, strip288From0.certified 11 (by decide +kernel)⟩

def strip288Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(12/35), (289/840)⟩, ⟨(-3/4), (-1/2)⟩, strip288From0.certified 12 (by decide +kernel)⟩

def strip288Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 13 (by decide +kernel)⟩

def strip288Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 14 (by decide +kernel)⟩

def strip288Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(12/35), (289/840)⟩, ⟨0, (1/2)⟩, strip288From0.certified 15 (by decide +kernel)⟩

def strip288Box0 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-151611/100000), (-9503/12500)⟩, (389/3125), (46067/50000), (31/80), (59781/100000), (389/3125), (10069/100000), (388045921607/336000000000), ⟨(4746642207/10000000000), (4831758013/10000000000)⟩, ⟨(-732547664108943/1000000000000000), (-45107340893121/125000000000000)⟩⟩,
   [⟨⟨(12/35), (289/840)⟩, [strip288Cell0, strip288Cell1]⟩]⟩

theorem strip288Box0_checked : strip288Box0.check 16 = true := by decide +kernel

def strip288Box1 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-3041/4000), (36937/100000)⟩, (769/5000), (90283/100000), (8149/20000), (62133/100000), (769/5000), (773/6250), (388045921607/336000000000), ⟨(4746642207/10000000000), (4850684023/10000000000)⟩, ⟨(-14750930113943/40000000000000), (179169715757551/1000000000000000)⟩⟩,
   [⟨⟨(12/35), (1153/3360)⟩, [strip288Cell2, strip288Cell3, strip288Cell5, strip288Cell11, strip288Cell12, strip288Cell13]⟩,
    ⟨⟨(1153/3360), (219750930113943/640000000000000)⟩, [strip288Cell2, strip288Cell4, strip288Cell6, strip288Cell11, strip288Cell12, strip288Cell13]⟩,
    ⟨⟨(219750930113943/640000000000000), (577/1680)⟩, [strip288Cell4, strip288Cell6, strip288Cell11, strip288Cell12, strip288Cell13]⟩,
    ⟨⟨(577/1680), (11/32)⟩, [strip288Cell7, strip288Cell9, strip288Cell11, strip288Cell12, strip288Cell13]⟩,
    ⟨⟨(11/32), (289/840)⟩, [strip288Cell8, strip288Cell10, strip288Cell11, strip288Cell12, strip288Cell13]⟩]⟩

theorem strip288Box1_checked : strip288Box1.check 16 = true := by decide +kernel

def strip288Box2 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(4617/12500), (110143/100000)⟩, (9227/100000), (588/625), (17669/50000), (56449/100000), (9227/100000), (3783/50000), (388045921607/336000000000), ⟨(4746642207/10000000000), (300680043/625000000)⟩, ⟨(21915247069719/125000000000000), (33117801976149/62500000000000)⟩⟩,
   [⟨⟨(12/35), (289/840)⟩, [strip288Cell14, strip288Cell15]⟩]⟩

theorem strip288Box2_checked : strip288Box2.check 16 = true := by decide +kernel

def strip288Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip288Box0, strip288Box0_checked⟩,
   ⟨strip288Box1, strip288Box1_checked⟩,
   ⟨strip288Box2, strip288Box2_checked⟩]

end Sharp.Step16.CountPlacement
