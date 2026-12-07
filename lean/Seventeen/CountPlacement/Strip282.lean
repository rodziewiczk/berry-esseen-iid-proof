module

public import Seventeen.Cover.Strip282

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip282Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From0.certified 0 (by decide +kernel)⟩

def strip282Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(47/140), (283/840)⟩, ⟨0, (1/16)⟩, strip282From0.certified 1 (by decide +kernel)⟩

def strip282Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(47/140), (113/336)⟩, ⟨(1/16), (3/32)⟩, strip282From0.certified 2 (by decide +kernel)⟩

def strip282Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(47/140), (1129/3360)⟩, ⟨(3/32), (1/8)⟩, strip282From0.certified 3 (by decide +kernel)⟩

def strip282Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1129/3360), (113/336)⟩, ⟨(3/32), (1/8)⟩, strip282From0.certified 4 (by decide +kernel)⟩

def strip282Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(113/336), (283/840)⟩, ⟨(1/16), (3/32)⟩, strip282From0.certified 5 (by decide +kernel)⟩

def strip282Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(113/336), (377/1120)⟩, ⟨(3/32), (1/8)⟩, strip282From0.certified 6 (by decide +kernel)⟩

def strip282Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(377/1120), (283/840)⟩, ⟨(3/32), (1/8)⟩, strip282From0.certified 7 (by decide +kernel)⟩

def strip282Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(47/140), (1129/3360)⟩, ⟨(1/8), (9/64)⟩, strip282From0.certified 8 (by decide +kernel)⟩

def strip282Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(47/140), (2257/6720)⟩, ⟨(9/64), (5/32)⟩, strip282From0.certified 9 (by decide +kernel)⟩

def strip282Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(2257/6720), (1129/3360)⟩, ⟨(9/64), (5/32)⟩, strip282From0.certified 10 (by decide +kernel)⟩

def strip282Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1129/3360), (113/336)⟩, ⟨(1/8), (9/64)⟩, strip282From0.certified 11 (by decide +kernel)⟩

def strip282Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1129/3360), (753/2240)⟩, ⟨(9/64), (5/32)⟩, strip282From0.certified 12 (by decide +kernel)⟩

def strip282Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(753/2240), (113/336)⟩, ⟨(9/64), (5/32)⟩, strip282From0.certified 13 (by decide +kernel)⟩

def strip282Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(47/140), (2257/6720)⟩, ⟨(5/32), (11/64)⟩, strip282From0.certified 14 (by decide +kernel)⟩

def strip282Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(2257/6720), (1129/3360)⟩, ⟨(5/32), (11/64)⟩, strip282From0.certified 15 (by decide +kernel)⟩

def strip282Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(47/140), (1129/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip282From16.certified 0 (by decide +kernel)⟩

def strip282Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(1129/3360), (753/2240)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 1 (by decide +kernel)⟩

def strip282Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(753/2240), (113/336)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 2 (by decide +kernel)⟩

def strip282Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(1129/3360), (113/336)⟩, ⟨(-53/64), (-13/16)⟩, strip282From16.certified 3 (by decide +kernel)⟩

def strip282Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(113/336), (377/1120)⟩, ⟨(1/8), (9/64)⟩, strip282From16.certified 4 (by decide +kernel)⟩

def strip282Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(113/336), (323/960)⟩, ⟨(9/64), (5/32)⟩, strip282From16.certified 5 (by decide +kernel)⟩

def strip282Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(323/960), (377/1120)⟩, ⟨(9/64), (5/32)⟩, strip282From16.certified 6 (by decide +kernel)⟩

def strip282Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(377/1120), (283/840)⟩, ⟨(1/8), (9/64)⟩, strip282From16.certified 7 (by decide +kernel)⟩

def strip282Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(377/1120), (2263/6720)⟩, ⟨(9/64), (5/32)⟩, strip282From16.certified 8 (by decide +kernel)⟩

def strip282Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2263/6720), (283/840)⟩, ⟨(9/64), (5/32)⟩, strip282From16.certified 9 (by decide +kernel)⟩

def strip282Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(113/336), (323/960)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 10 (by decide +kernel)⟩

def strip282Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(323/960), (377/1120)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 11 (by decide +kernel)⟩

def strip282Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(113/336), (377/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip282From16.certified 12 (by decide +kernel)⟩

def strip282Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(377/1120), (2263/6720)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 13 (by decide +kernel)⟩

def strip282Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(2263/6720), (283/840)⟩, ⟨(5/32), (11/64)⟩, strip282From16.certified 14 (by decide +kernel)⟩

def strip282Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(377/1120), (283/840)⟩, ⟨(-53/64), (-13/16)⟩, strip282From16.certified 15 (by decide +kernel)⟩

def strip282Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(47/140), (113/336)⟩, ⟨(-13/16), (-3/4)⟩, strip282From32.certified 0 (by decide +kernel)⟩

def strip282Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(113/336), (283/840)⟩, ⟨(-13/16), (-3/4)⟩, strip282From32.certified 1 (by decide +kernel)⟩

def strip282Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(47/140), (283/840)⟩, ⟨(-3/4), (-1/2)⟩, strip282From32.certified 2 (by decide +kernel)⟩

def strip282Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From32.certified 3 (by decide +kernel)⟩

def strip282Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(47/140), (283/840)⟩, ⟨(-1/2), 0⟩, strip282From32.certified 4 (by decide +kernel)⟩

def strip282Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(47/140), (283/840)⟩, ⟨0, (1/2)⟩, strip282From32.certified 5 (by decide +kernel)⟩

def strip282Box0 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(-177737/100000), (4513/12500)⟩, (17273/100000), (44969/50000), (21379/50000), (3231/5000), (17273/100000), (13467/100000), (98315052893/84000000000), ⟨(4722395621/10000000000), (4832810069/10000000000)⟩, ⟨(-858969163233853/1000000000000000), (21810471841397/125000000000000)⟩⟩,
   [⟨⟨(47/140), (2257/6720)⟩, [strip282Cell0, strip282Cell1, strip282Cell2, strip282Cell3, strip282Cell8, strip282Cell9, strip282Cell14, strip282Cell16, strip282Cell32, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(2257/6720), (1129/3360)⟩, [strip282Cell0, strip282Cell1, strip282Cell2, strip282Cell3, strip282Cell8, strip282Cell10, strip282Cell15, strip282Cell16, strip282Cell32, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(1129/3360), (753/2240)⟩, [strip282Cell0, strip282Cell1, strip282Cell2, strip282Cell4, strip282Cell11, strip282Cell12, strip282Cell17, strip282Cell19, strip282Cell32, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(753/2240), (113/336)⟩, [strip282Cell0, strip282Cell1, strip282Cell2, strip282Cell4, strip282Cell11, strip282Cell13, strip282Cell18, strip282Cell19, strip282Cell32, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(113/336), (323/960)⟩, [strip282Cell0, strip282Cell1, strip282Cell5, strip282Cell6, strip282Cell20, strip282Cell21, strip282Cell26, strip282Cell28, strip282Cell33, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(323/960), (377/1120)⟩, [strip282Cell0, strip282Cell1, strip282Cell5, strip282Cell6, strip282Cell20, strip282Cell22, strip282Cell27, strip282Cell28, strip282Cell33, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(377/1120), (2263/6720)⟩, [strip282Cell0, strip282Cell1, strip282Cell5, strip282Cell7, strip282Cell23, strip282Cell24, strip282Cell29, strip282Cell31, strip282Cell33, strip282Cell34, strip282Cell35]⟩,
    ⟨⟨(2263/6720), (283/840)⟩, [strip282Cell0, strip282Cell1, strip282Cell5, strip282Cell7, strip282Cell23, strip282Cell25, strip282Cell30, strip282Cell31, strip282Cell33, strip282Cell34, strip282Cell35]⟩]⟩

theorem strip282Box0_checked : strip282Box0.check 17 = true := by decide +kernel

def strip282Box1 : CountCover :=
  ⟨⟨⟨(47/140), (283/840)⟩, ⟨(36103/100000), (5483/5000)⟩, (4461/50000), (47337/50000), (8667/25000), (7067/12500), (4461/50000), (3573/50000), (98315052893/84000000000), ⟨(4722395621/10000000000), (2390858521/5000000000)⟩, ⟨(170492649104963/1000000000000000), (13109077270643/25000000000000)⟩⟩,
   [⟨⟨(47/140), (283/840)⟩, [strip282Cell36, strip282Cell37]⟩]⟩

theorem strip282Box1_checked : strip282Box1.check 17 = true := by decide +kernel

def strip282Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip282Box0, strip282Box0_checked⟩,
   ⟨strip282Box1, strip282Box1_checked⟩]

end Sharp.Seventeen.CountPlacement
