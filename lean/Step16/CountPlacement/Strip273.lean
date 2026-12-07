module

public import Step16.Cover.Strip273

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip273Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(13/40), (137/420)⟩, ⟨(1/4), (1/2)⟩, strip273From0.certified 0 (by decide +kernel)⟩

def strip273Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 1 (by decide +kernel)⟩

def strip273Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 2 (by decide +kernel)⟩

def strip273Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/16)⟩, strip273From0.certified 3 (by decide +kernel)⟩

def strip273Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(13/40), (1093/3360)⟩, ⟨(1/16), (3/32)⟩, strip273From0.certified 4 (by decide +kernel)⟩

def strip273Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(1/16), (3/32)⟩, strip273From0.certified 5 (by decide +kernel)⟩

def strip273Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(13/40), (1093/3360)⟩, ⟨(3/32), (1/8)⟩, strip273From0.certified 6 (by decide +kernel)⟩

def strip273Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(3/32), (1/8)⟩, strip273From0.certified 7 (by decide +kernel)⟩

def strip273Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(547/1680), (73/224)⟩, ⟨(1/16), (3/32)⟩, strip273From0.certified 8 (by decide +kernel)⟩

def strip273Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(73/224), (137/420)⟩, ⟨(1/16), (3/32)⟩, strip273From0.certified 9 (by decide +kernel)⟩

def strip273Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(547/1680), (73/224)⟩, ⟨(3/32), (1/8)⟩, strip273From0.certified 10 (by decide +kernel)⟩

def strip273Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(73/224), (137/420)⟩, ⟨(3/32), (1/8)⟩, strip273From0.certified 11 (by decide +kernel)⟩

def strip273Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(13/40), (1093/3360)⟩, ⟨(1/8), (5/32)⟩, strip273From0.certified 12 (by decide +kernel)⟩

def strip273Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(1/8), (5/32)⟩, strip273From0.certified 13 (by decide +kernel)⟩

def strip273Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(13/40), (1093/3360)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 14 (by decide +kernel)⟩

def strip273Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1093/3360), (547/1680)⟩, ⟨(5/32), (3/16)⟩, strip273From0.certified 15 (by decide +kernel)⟩

def strip273Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(547/1680), (73/224)⟩, ⟨(1/8), (5/32)⟩, strip273From16.certified 0 (by decide +kernel)⟩

def strip273Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(73/224), (137/420)⟩, ⟨(1/8), (5/32)⟩, strip273From16.certified 1 (by decide +kernel)⟩

def strip273Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(547/1680), (73/224)⟩, ⟨(5/32), (3/16)⟩, strip273From16.certified 2 (by decide +kernel)⟩

def strip273Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(73/224), (137/420)⟩, ⟨(5/32), (3/16)⟩, strip273From16.certified 3 (by decide +kernel)⟩

def strip273Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(13/40), (547/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip273From16.certified 4 (by decide +kernel)⟩

def strip273Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(547/1680), (137/420)⟩, ⟨(-13/16), (-3/4)⟩, strip273From16.certified 5 (by decide +kernel)⟩

def strip273Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(13/40), (137/420)⟩, ⟨(-3/4), (-1/2)⟩, strip273From16.certified 6 (by decide +kernel)⟩

def strip273Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/2)⟩, strip273From16.certified 7 (by decide +kernel)⟩

def strip273Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From16.certified 8 (by decide +kernel)⟩

def strip273Box0 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-7837/5000), (-3839/5000)⟩, (2939/20000), (91067/100000), (20841/50000), (64767/100000), (2939/20000), (2759/25000), (836771862819/700000000000), ⟨(2341874249/5000000000), (4785129303/10000000000)⟩, ⟨(-37501058347611/50000000000000), (-8990455241911/25000000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell0, strip273Cell1]⟩]⟩

theorem strip273Box0_checked : strip273Box0.check 16 = true := by decide +kernel

def strip273Box1 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-76781/100000), (36433/100000)⟩, (2239/12500), (11133/12500), (21991/50000), (67031/100000), (2239/12500), (6733/50000), (836771862819/700000000000), ⟨(2341874249/5000000000), (2403046241/5000000000)⟩, ⟨(-184508293430221/500000000000000), (87550183698353/500000000000000)⟩⟩,
   [⟨⟨(13/40), (1093/3360)⟩, [strip273Cell2, strip273Cell3, strip273Cell4, strip273Cell6, strip273Cell12, strip273Cell14, strip273Cell20, strip273Cell22]⟩,
    ⟨⟨(1093/3360), (547/1680)⟩, [strip273Cell2, strip273Cell3, strip273Cell5, strip273Cell7, strip273Cell13, strip273Cell15, strip273Cell20, strip273Cell22]⟩,
    ⟨⟨(547/1680), (73/224)⟩, [strip273Cell2, strip273Cell3, strip273Cell8, strip273Cell10, strip273Cell16, strip273Cell18, strip273Cell21, strip273Cell22]⟩,
    ⟨⟨(73/224), (137/420)⟩, [strip273Cell2, strip273Cell3, strip273Cell9, strip273Cell11, strip273Cell17, strip273Cell19, strip273Cell21, strip273Cell22]⟩]⟩

theorem strip273Box1_checked : strip273Box1.check 16 = true := by decide +kernel

def strip273Box2 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(2277/6250), (11937/10000)⟩, (443/4000), (93193/100000), (18909/50000), (60847/100000), (443/4000), (1053/12500), (836771862819/700000000000), ⟨(2341874249/5000000000), (148794677/312500000)⟩, ⟨(5332447664973/31250000000000), (1776162059349/3125000000000)⟩⟩,
   [⟨⟨(13/40), (137/420)⟩, [strip273Cell23, strip273Cell24]⟩]⟩

theorem strip273Box2_checked : strip273Box2.check 16 = true := by decide +kernel

def strip273Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip273Box0, strip273Box0_checked⟩,
   ⟨strip273Box1, strip273Box1_checked⟩,
   ⟨strip273Box2, strip273Box2_checked⟩]

end Sharp.Step16.CountPlacement
