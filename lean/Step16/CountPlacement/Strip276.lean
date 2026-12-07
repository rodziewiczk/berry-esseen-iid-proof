module

public import Step16.Cover.Strip276

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 0 (by decide +kernel)⟩

def strip276Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 1 (by decide +kernel)⟩

def strip276Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(23/70), (277/840)⟩, ⟨0, (1/16)⟩, strip276From0.certified 2 (by decide +kernel)⟩

def strip276Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(23/70), (79/240)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 3 (by decide +kernel)⟩

def strip276Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(23/70), (221/672)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 4 (by decide +kernel)⟩

def strip276Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(23/70), (2209/6720)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 5 (by decide +kernel)⟩

def strip276Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(2209/6720), (221/672)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 6 (by decide +kernel)⟩

def strip276Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(221/672), (79/240)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 7 (by decide +kernel)⟩

def strip276Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(221/672), (737/2240)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 8 (by decide +kernel)⟩

def strip276Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(737/2240), (79/240)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 9 (by decide +kernel)⟩

def strip276Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(79/240), (277/840)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 10 (by decide +kernel)⟩

def strip276Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(79/240), (369/1120)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 11 (by decide +kernel)⟩

def strip276Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(79/240), (2213/6720)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 12 (by decide +kernel)⟩

def strip276Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 13 (by decide +kernel)⟩

def strip276Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(369/1120), (277/840)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 14 (by decide +kernel)⟩

def strip276Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(369/1120), (443/1344)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 15 (by decide +kernel)⟩

def strip276Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(443/1344), (277/840)⟩, ⟨(7/64), (1/8)⟩, strip276From16.certified 0 (by decide +kernel)⟩

def strip276Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(23/70), (2209/6720)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 1 (by decide +kernel)⟩

def strip276Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(2209/6720), (221/672)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 2 (by decide +kernel)⟩

def strip276Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(23/70), (2209/6720)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 3 (by decide +kernel)⟩

def strip276Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2209/6720), (221/672)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 4 (by decide +kernel)⟩

def strip276Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(221/672), (737/2240)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 5 (by decide +kernel)⟩

def strip276Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(737/2240), (79/240)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 6 (by decide +kernel)⟩

def strip276Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(221/672), (737/2240)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 7 (by decide +kernel)⟩

def strip276Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(737/2240), (79/240)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 8 (by decide +kernel)⟩

def strip276Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(23/70), (2209/6720)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 9 (by decide +kernel)⟩

def strip276Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2209/6720), (221/672)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 10 (by decide +kernel)⟩

def strip276Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(23/70), (221/672)⟩, ⟨(-53/64), (-13/16)⟩, strip276From16.certified 11 (by decide +kernel)⟩

def strip276Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(221/672), (737/2240)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 12 (by decide +kernel)⟩

def strip276Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(737/2240), (79/240)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 13 (by decide +kernel)⟩

def strip276Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(221/672), (79/240)⟩, ⟨(-53/64), (-13/16)⟩, strip276From16.certified 14 (by decide +kernel)⟩

def strip276Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(79/240), (2213/6720)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 15 (by decide +kernel)⟩

def strip276Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 0 (by decide +kernel)⟩

def strip276Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(79/240), (2213/6720)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 1 (by decide +kernel)⟩

def strip276Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 2 (by decide +kernel)⟩

def strip276Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(369/1120), (443/1344)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 3 (by decide +kernel)⟩

def strip276Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(443/1344), (277/840)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 4 (by decide +kernel)⟩

def strip276Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(369/1120), (443/1344)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 5 (by decide +kernel)⟩

def strip276Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(443/1344), (277/840)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 6 (by decide +kernel)⟩

def strip276Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(79/240), (2213/6720)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 7 (by decide +kernel)⟩

def strip276Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 8 (by decide +kernel)⟩

def strip276Cell41 : CountRectangle :=
  ⟨41, 6, ⟨(79/240), (369/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip276From32.certified 9 (by decide +kernel)⟩

def strip276Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(369/1120), (443/1344)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 10 (by decide +kernel)⟩

def strip276Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(443/1344), (277/840)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 11 (by decide +kernel)⟩

def strip276Cell44 : CountRectangle :=
  ⟨44, 6, ⟨(369/1120), (277/840)⟩, ⟨(-53/64), (-13/16)⟩, strip276From32.certified 12 (by decide +kernel)⟩

def strip276Cell45 : CountRectangle :=
  ⟨45, 6, ⟨(23/70), (79/240)⟩, ⟨(-13/16), (-3/4)⟩, strip276From32.certified 13 (by decide +kernel)⟩

def strip276Cell46 : CountRectangle :=
  ⟨46, 6, ⟨(79/240), (277/840)⟩, ⟨(-13/16), (-3/4)⟩, strip276From32.certified 14 (by decide +kernel)⟩

def strip276Cell47 : CountRectangle :=
  ⟨47, 6, ⟨(23/70), (277/840)⟩, ⟨(-3/4), (-1/2)⟩, strip276From32.certified 15 (by decide +kernel)⟩

def strip276Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(23/70), (277/840)⟩, ⟨0, (1/2)⟩, strip276From48.certified 0 (by decide +kernel)⟩

def strip276Cell49 : CountRectangle :=
  ⟨49, 6, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From48.certified 1 (by decide +kernel)⟩

def strip276Box0 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-1949/1250), (-19149/25000)⟩, (1399/10000), (91427/100000), (40833/100000), (31747/50000), (1399/10000), (5341/50000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4793357289/10000000000)⟩, ⟨(-9342253356261/12500000000000), (-89941661491773/250000000000000)⟩⟩,
   [⟨⟨(23/70), (277/840)⟩, [strip276Cell0]⟩]⟩

theorem strip276Box0_checked : strip276Box0.check 16 = true := by decide +kernel

def strip276Box1 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-76597/100000), (9139/25000)⟩, (693/4000), (22339/25000), (21593/50000), (65911/100000), (693/4000), (659/5000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4815050529/10000000000)⟩, ⟨(-368818425369813/1000000000000000), (44004746784531/250000000000000)⟩⟩,
   [⟨⟨(23/70), (2209/6720)⟩, [strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell4, strip276Cell5, strip276Cell17, strip276Cell19, strip276Cell25, strip276Cell27, strip276Cell45, strip276Cell47]⟩,
    ⟨⟨(2209/6720), (221/672)⟩, [strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell4, strip276Cell6, strip276Cell18, strip276Cell20, strip276Cell26, strip276Cell27, strip276Cell45, strip276Cell47]⟩,
    ⟨⟨(221/672), (737/2240)⟩, [strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell7, strip276Cell8, strip276Cell21, strip276Cell23, strip276Cell28, strip276Cell30, strip276Cell45, strip276Cell47]⟩,
    ⟨⟨(737/2240), (79/240)⟩, [strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell7, strip276Cell9, strip276Cell22, strip276Cell24, strip276Cell29, strip276Cell30, strip276Cell45, strip276Cell47]⟩,
    ⟨⟨(79/240), (2213/6720)⟩, [strip276Cell1, strip276Cell2, strip276Cell10, strip276Cell11, strip276Cell12, strip276Cell31, strip276Cell33, strip276Cell39, strip276Cell41, strip276Cell46, strip276Cell47]⟩,
    ⟨⟨(2213/6720), (369/1120)⟩, [strip276Cell1, strip276Cell2, strip276Cell10, strip276Cell11, strip276Cell13, strip276Cell32, strip276Cell34, strip276Cell40, strip276Cell41, strip276Cell46, strip276Cell47]⟩,
    ⟨⟨(369/1120), (443/1344)⟩, [strip276Cell1, strip276Cell2, strip276Cell10, strip276Cell14, strip276Cell15, strip276Cell35, strip276Cell37, strip276Cell42, strip276Cell44, strip276Cell46, strip276Cell47]⟩,
    ⟨⟨(443/1344), (277/840)⟩, [strip276Cell1, strip276Cell2, strip276Cell10, strip276Cell14, strip276Cell16, strip276Cell36, strip276Cell38, strip276Cell43, strip276Cell44, strip276Cell46, strip276Cell47]⟩]⟩

theorem strip276Box1_checked : strip276Box1.check 16 = true := by decide +kernel

def strip276Box2 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(7311/20000), (5869/5000)⟩, (2133/20000), (23347/25000), (4661/12500), (2399/4000), (2133/20000), (8237/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (1192907729/2500000000)⟩, ⟨(34339312087647/200000000000000), (7001175461501/12500000000000)⟩⟩,
   [⟨⟨(23/70), (277/840)⟩, [strip276Cell48, strip276Cell49]⟩]⟩

theorem strip276Box2_checked : strip276Box2.check 16 = true := by decide +kernel

def strip276Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip276Box0, strip276Box0_checked⟩,
   ⟨strip276Box1, strip276Box1_checked⟩,
   ⟨strip276Box2, strip276Box2_checked⟩]

end Sharp.Step16.CountPlacement
