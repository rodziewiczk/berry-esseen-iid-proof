module

public import Seventeen.Cover.Strip264

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip264Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 0 (by decide +kernel)⟩

def strip264Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(5350879539790197/17000000000000000), (53/168)⟩, ⟨0, (1/4)⟩, strip264From0.certified 1 (by decide +kernel)⟩

def strip264Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(11/35), (83735760072689/265625000000000)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 2 (by decide +kernel)⟩

def strip264Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/35), (53/168)⟩, ⟨0, (1/16)⟩, strip264From0.certified 3 (by decide +kernel)⟩

def strip264Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/35), (529/1680)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 4 (by decide +kernel)⟩

def strip264Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(529/1680), (53/168)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 5 (by decide +kernel)⟩

def strip264Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/35), (151/480)⟩, ⟨(1/8), (5/32)⟩, strip264From0.certified 6 (by decide +kernel)⟩

def strip264Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(151/480), (529/1680)⟩, ⟨(1/8), (5/32)⟩, strip264From0.certified 7 (by decide +kernel)⟩

def strip264Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/35), (151/480)⟩, ⟨(5/32), (3/16)⟩, strip264From0.certified 8 (by decide +kernel)⟩

def strip264Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(151/480), (529/1680)⟩, ⟨(5/32), (3/16)⟩, strip264From0.certified 9 (by decide +kernel)⟩

def strip264Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(529/1680), (353/1120)⟩, ⟨(1/8), (5/32)⟩, strip264From0.certified 10 (by decide +kernel)⟩

def strip264Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(353/1120), (53/168)⟩, ⟨(1/8), (5/32)⟩, strip264From0.certified 11 (by decide +kernel)⟩

def strip264Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(529/1680), (353/1120)⟩, ⟨(5/32), (3/16)⟩, strip264From0.certified 12 (by decide +kernel)⟩

def strip264Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(353/1120), (53/168)⟩, ⟨(5/32), (3/16)⟩, strip264From0.certified 13 (by decide +kernel)⟩

def strip264Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(11/35), (53/168)⟩, ⟨(-13/16), (-3/4)⟩, strip264From0.certified 14 (by decide +kernel)⟩

def strip264Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(11/35), (53/168)⟩, ⟨(-3/4), (-1/2)⟩, strip264From0.certified 15 (by decide +kernel)⟩

def strip264Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From16.certified 0 (by decide +kernel)⟩

def strip264Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(11/35), (53/168)⟩, ⟨(-1/2), (-1/4)⟩, strip264From16.certified 1 (by decide +kernel)⟩

def strip264Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(11/35), (53/168)⟩, ⟨(-1/4), 0⟩, strip264From16.certified 2 (by decide +kernel)⟩

def strip264Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(11/35), (53/168)⟩, ⟨0, (1/2)⟩, strip264From16.certified 3 (by decide +kernel)⟩

def strip264Box0 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-78461/50000), (-75583/100000)⟩, (13319/100000), (46249/50000), (19969/50000), (31897/50000), (13319/100000), (193/2000), (684595073521/560000000000), ⟨(4642307659/10000000000), (4730599007/10000000000)⟩, ⟨(-371167528688227/500000000000000), (-350879539790197/1000000000000000)⟩⟩,
   [⟨⟨(11/35), (5350879539790197/17000000000000000)⟩, [strip264Cell0]⟩,
    ⟨⟨(5350879539790197/17000000000000000), (53/168)⟩, [strip264Cell0, strip264Cell1]⟩]⟩

theorem strip264Box0_checked : strip264Box0.check 17 = true := by decide +kernel

def strip264Box1 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-2362/3125), (35499/100000)⟩, (2073/12500), (22667/25000), (1317/3125), (32843/50000), (2073/12500), (11911/100000), (1203601668851700310806299312431851234523427072195687383/985866791577417619445456946602458594891552734000000000), ⟨(4642307659/10000000000), (4750855269/10000000000)⟩, ⟨(-5610760072689/15625000000000), (168650611194231/1000000000000000)⟩⟩,
   [⟨⟨(11/35), (151/480)⟩, [strip264Cell2, strip264Cell3, strip264Cell4, strip264Cell6, strip264Cell8, strip264Cell14, strip264Cell15, strip264Cell16]⟩,
    ⟨⟨(151/480), (529/1680)⟩, [strip264Cell2, strip264Cell3, strip264Cell4, strip264Cell7, strip264Cell9, strip264Cell14, strip264Cell15, strip264Cell16]⟩,
    ⟨⟨(529/1680), (353/1120)⟩, [strip264Cell2, strip264Cell3, strip264Cell5, strip264Cell10, strip264Cell12, strip264Cell14, strip264Cell15, strip264Cell16]⟩,
    ⟨⟨(353/1120), (83735760072689/265625000000000)⟩, [strip264Cell2, strip264Cell3, strip264Cell5, strip264Cell11, strip264Cell13, strip264Cell14, strip264Cell15, strip264Cell16]⟩,
    ⟨⟨(83735760072689/265625000000000), (53/168)⟩, [strip264Cell3, strip264Cell5, strip264Cell11, strip264Cell13, strip264Cell14, strip264Cell15, strip264Cell16]⟩]⟩

theorem strip264Box1_checked : strip264Box1.check 17 = true := by decide +kernel

def strip264Box2 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(17749/50000), (73291/50000)⟩, (11349/50000), (8733/10000), (26347/50000), (15373/20000), (11349/50000), (16241/100000), (3587636308530587356490239841202989035158974191271/2967497206890640667452280259431220501022500000000), ⟨(4642307659/10000000000), (4788556447/10000000000)⟩, ⟨(82396318639591/500000000000000), (350958090557077/500000000000000)⟩⟩,
   [⟨⟨(11/35), (53/168)⟩, [strip264Cell17, strip264Cell18, strip264Cell19]⟩]⟩

theorem strip264Box2_checked : strip264Box2.check 17 = true := by decide +kernel

def strip264Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip264Box0, strip264Box0_checked⟩,
   ⟨strip264Box1, strip264Box1_checked⟩,
   ⟨strip264Box2, strip264Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
