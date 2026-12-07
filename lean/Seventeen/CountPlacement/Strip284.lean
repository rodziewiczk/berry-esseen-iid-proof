module

public import Seventeen.Cover.Strip284

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip284Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From0.certified 0 (by decide +kernel)⟩

def strip284Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(71/210), (569/1680)⟩, ⟨0, (1/16)⟩, strip284From0.certified 1 (by decide +kernel)⟩

def strip284Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(569/1680), (19/56)⟩, ⟨0, (1/16)⟩, strip284From0.certified 2 (by decide +kernel)⟩

def strip284Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(71/210), (569/1680)⟩, ⟨(1/16), (3/32)⟩, strip284From0.certified 3 (by decide +kernel)⟩

def strip284Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(71/210), (379/1120)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 4 (by decide +kernel)⟩

def strip284Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(379/1120), (569/1680)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 5 (by decide +kernel)⟩

def strip284Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(569/1680), (19/56)⟩, ⟨(1/16), (3/32)⟩, strip284From0.certified 6 (by decide +kernel)⟩

def strip284Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 7 (by decide +kernel)⟩

def strip284Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1139/3360), (19/56)⟩, ⟨(3/32), (1/8)⟩, strip284From0.certified 8 (by decide +kernel)⟩

def strip284Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(71/210), (379/1120)⟩, ⟨(1/8), (9/64)⟩, strip284From0.certified 9 (by decide +kernel)⟩

def strip284Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(71/210), (2273/6720)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 10 (by decide +kernel)⟩

def strip284Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(2273/6720), (379/1120)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 11 (by decide +kernel)⟩

def strip284Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(379/1120), (569/1680)⟩, ⟨(1/8), (5/32)⟩, strip284From0.certified 12 (by decide +kernel)⟩

def strip284Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(71/210), (2273/6720)⟩, ⟨(5/32), (11/64)⟩, strip284From0.certified 13 (by decide +kernel)⟩

def strip284Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2273/6720), (379/1120)⟩, ⟨(5/32), (11/64)⟩, strip284From0.certified 14 (by decide +kernel)⟩

def strip284Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(71/210), (2273/6720)⟩, ⟨(11/64), (3/16)⟩, strip284From0.certified 15 (by decide +kernel)⟩

def strip284Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2273/6720), (379/1120)⟩, ⟨(11/64), (3/16)⟩, strip284From16.certified 0 (by decide +kernel)⟩

def strip284Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(379/1120), (65/192)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 1 (by decide +kernel)⟩

def strip284Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(65/192), (569/1680)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 2 (by decide +kernel)⟩

def strip284Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(379/1120), (65/192)⟩, ⟨(11/64), (3/16)⟩, strip284From16.certified 3 (by decide +kernel)⟩

def strip284Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(65/192), (569/1680)⟩, ⟨(11/64), (3/16)⟩, strip284From16.certified 4 (by decide +kernel)⟩

def strip284Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(1/8), (5/32)⟩, strip284From16.certified 5 (by decide +kernel)⟩

def strip284Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(1139/3360), (19/56)⟩, ⟨(1/8), (5/32)⟩, strip284From16.certified 6 (by decide +kernel)⟩

def strip284Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(569/1680), (759/2240)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 7 (by decide +kernel)⟩

def strip284Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(759/2240), (1139/3360)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 8 (by decide +kernel)⟩

def strip284Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(569/1680), (759/2240)⟩, ⟨(11/64), (3/16)⟩, strip284From16.certified 9 (by decide +kernel)⟩

def strip284Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(759/2240), (1139/3360)⟩, ⟨(11/64), (3/16)⟩, strip284From16.certified 10 (by decide +kernel)⟩

def strip284Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(1139/3360), (2279/6720)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 11 (by decide +kernel)⟩

def strip284Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(2279/6720), (19/56)⟩, ⟨(5/32), (11/64)⟩, strip284From16.certified 12 (by decide +kernel)⟩

def strip284Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(1139/3360), (19/56)⟩, ⟨(-53/64), (-13/16)⟩, strip284From16.certified 13 (by decide +kernel)⟩

def strip284Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(71/210), (569/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip284From16.certified 14 (by decide +kernel)⟩

def strip284Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(569/1680), (19/56)⟩, ⟨(-13/16), (-3/4)⟩, strip284From16.certified 15 (by decide +kernel)⟩

def strip284Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(71/210), (19/56)⟩, ⟨(-3/4), (-1/2)⟩, strip284From32.certified 0 (by decide +kernel)⟩

def strip284Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From32.certified 1 (by decide +kernel)⟩

def strip284Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(71/210), (19/56)⟩, ⟨0, (1/4)⟩, strip284From32.certified 2 (by decide +kernel)⟩

def strip284Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(71/210), (19/56)⟩, ⟨(1/4), (1/2)⟩, strip284From32.certified 3 (by decide +kernel)⟩

def strip284Box0 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-89829/50000), (135451/100000)⟩, (8787/50000), (89747/100000), (4321/10000), (12979/20000), (8787/50000), (6909/50000), (46605846979/40000000000), ⟨(2365305731/5000000000), (968521689/2000000000)⟩, ⟨(-87001334801181/100000000000000), (131187231296739/200000000000000)⟩⟩,
   [⟨⟨(71/210), (2273/6720)⟩, [strip284Cell0, strip284Cell1, strip284Cell3, strip284Cell4, strip284Cell9, strip284Cell10, strip284Cell13, strip284Cell15, strip284Cell30, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(2273/6720), (379/1120)⟩, [strip284Cell0, strip284Cell1, strip284Cell3, strip284Cell4, strip284Cell9, strip284Cell11, strip284Cell14, strip284Cell16, strip284Cell30, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(379/1120), (65/192)⟩, [strip284Cell0, strip284Cell1, strip284Cell3, strip284Cell5, strip284Cell12, strip284Cell17, strip284Cell19, strip284Cell30, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(65/192), (569/1680)⟩, [strip284Cell0, strip284Cell1, strip284Cell3, strip284Cell5, strip284Cell12, strip284Cell18, strip284Cell20, strip284Cell30, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(569/1680), (759/2240)⟩, [strip284Cell0, strip284Cell2, strip284Cell6, strip284Cell7, strip284Cell21, strip284Cell23, strip284Cell25, strip284Cell31, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(759/2240), (1139/3360)⟩, [strip284Cell0, strip284Cell2, strip284Cell6, strip284Cell7, strip284Cell21, strip284Cell24, strip284Cell26, strip284Cell31, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(1139/3360), (2279/6720)⟩, [strip284Cell0, strip284Cell2, strip284Cell6, strip284Cell8, strip284Cell22, strip284Cell27, strip284Cell29, strip284Cell31, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩,
    ⟨⟨(2279/6720), (19/56)⟩, [strip284Cell0, strip284Cell2, strip284Cell6, strip284Cell8, strip284Cell22, strip284Cell28, strip284Cell29, strip284Cell31, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35]⟩]⟩

theorem strip284Box0_checked : strip284Box0.check 17 = true := by decide +kernel

def strip284Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip284Box0, strip284Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
