module

public import Eighteen.Cover.Strip263

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip263Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 0 (by decide +kernel)⟩

def strip263Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(263/840), (527/1680)⟩, ⟨0, (1/16)⟩, strip263From0.certified 1 (by decide +kernel)⟩

def strip263Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(527/1680), (11/35)⟩, ⟨0, (1/16)⟩, strip263From0.certified 2 (by decide +kernel)⟩

def strip263Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(263/840), (527/1680)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 3 (by decide +kernel)⟩

def strip263Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(527/1680), (11/35)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 4 (by decide +kernel)⟩

def strip263Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(263/840), (351/1120)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 5 (by decide +kernel)⟩

def strip263Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(351/1120), (527/1680)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 6 (by decide +kernel)⟩

def strip263Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(263/840), (351/1120)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 7 (by decide +kernel)⟩

def strip263Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(351/1120), (527/1680)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 8 (by decide +kernel)⟩

def strip263Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(527/1680), (211/672)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 9 (by decide +kernel)⟩

def strip263Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(211/672), (11/35)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 10 (by decide +kernel)⟩

def strip263Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(527/1680), (211/672)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 11 (by decide +kernel)⟩

def strip263Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(211/672), (11/35)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 12 (by decide +kernel)⟩

def strip263Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(263/840), (351/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip263From0.certified 13 (by decide +kernel)⟩

def strip263Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(351/1120), (527/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip263From0.certified 14 (by decide +kernel)⟩

def strip263Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(263/840), (527/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip263From0.certified 15 (by decide +kernel)⟩

def strip263Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(527/1680), (211/672)⟩, ⟨(-13/16), (-25/32)⟩, strip263From16.certified 0 (by decide +kernel)⟩

def strip263Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(211/672), (11/35)⟩, ⟨(-13/16), (-25/32)⟩, strip263From16.certified 1 (by decide +kernel)⟩

def strip263Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(527/1680), (11/35)⟩, ⟨(-25/32), (-3/4)⟩, strip263From16.certified 2 (by decide +kernel)⟩

def strip263Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(263/840), (11/35)⟩, ⟨(-3/4), (-1/2)⟩, strip263From16.certified 3 (by decide +kernel)⟩

def strip263Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From16.certified 4 (by decide +kernel)⟩

def strip263Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(263/840), (11/35)⟩, ⟨0, (1/4)⟩, strip263From16.certified 5 (by decide +kernel)⟩

def strip263Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(263/840), (11/35)⟩, ⟨(1/4), (1/2)⟩, strip263From16.certified 6 (by decide +kernel)⟩

def strip263Box0 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-5711/3125), (139459/100000)⟩, (2309/12500), (90267/100000), (43889/100000), (16909/25000), (2309/12500), (2629/20000), (93159530953897113912513246861057771648649754331367600934457/76201748353753047262669507332148853367227858020977343750000), ⟨(927505493/2000000000), (4751551603/10000000000)⟩, ⟨(-27136111204733/31250000000000), (662646635002777/1000000000000000)⟩⟩,
   [⟨⟨(263/840), (351/1120)⟩, [strip263Cell0, strip263Cell1, strip263Cell3, strip263Cell5, strip263Cell7, strip263Cell13, strip263Cell15, strip263Cell19, strip263Cell20, strip263Cell21, strip263Cell22]⟩,
    ⟨⟨(351/1120), (527/1680)⟩, [strip263Cell0, strip263Cell1, strip263Cell3, strip263Cell6, strip263Cell8, strip263Cell14, strip263Cell15, strip263Cell19, strip263Cell20, strip263Cell21, strip263Cell22]⟩,
    ⟨⟨(527/1680), (211/672)⟩, [strip263Cell0, strip263Cell2, strip263Cell4, strip263Cell9, strip263Cell11, strip263Cell16, strip263Cell18, strip263Cell19, strip263Cell20, strip263Cell21, strip263Cell22]⟩,
    ⟨⟨(211/672), (11/35)⟩, [strip263Cell0, strip263Cell2, strip263Cell4, strip263Cell10, strip263Cell12, strip263Cell17, strip263Cell18, strip263Cell19, strip263Cell20, strip263Cell21, strip263Cell22]⟩]⟩

theorem strip263Box0_checked : strip263Box0.check 18 = true := by decide +kernel

def strip263Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip263Box0, strip263Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
