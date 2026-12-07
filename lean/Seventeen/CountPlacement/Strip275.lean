module

public import Seventeen.Cover.Strip275

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip275Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 0 (by decide +kernel)⟩

def strip275Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/4)⟩, strip275From0.certified 1 (by decide +kernel)⟩

def strip275Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(55/168), (367/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip275From0.certified 2 (by decide +kernel)⟩

def strip275Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(367/1120), (551/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip275From0.certified 3 (by decide +kernel)⟩

def strip275Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(55/168), (551/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip275From0.certified 4 (by decide +kernel)⟩

def strip275Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(551/1680), (44631961197191/136000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip275From0.certified 5 (by decide +kernel)⟩

def strip275Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(551/1680), (23/70)⟩, ⟨(-25/32), (-3/4)⟩, strip275From0.certified 6 (by decide +kernel)⟩

def strip275Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(55/168), (23/70)⟩, ⟨(-3/4), (-1/2)⟩, strip275From0.certified 7 (by decide +kernel)⟩

def strip275Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(55/168), (23/70)⟩, ⟨(-1/2), (-1/4)⟩, strip275From0.certified 8 (by decide +kernel)⟩

def strip275Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(27883813653139/85000000000000), (23/70)⟩, ⟨(-1/4), 0⟩, strip275From0.certified 9 (by decide +kernel)⟩

def strip275Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 10 (by decide +kernel)⟩

def strip275Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(55/168), (23/70)⟩, ⟨0, (1/2)⟩, strip275From0.certified 11 (by decide +kernel)⟩

def strip275Box0 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-152561/100000), (-18711/25000)⟩, (6091/50000), (92931/100000), (7633/20000), (60723/100000), (6091/50000), (4663/50000), (416380709741/350000000000), ⟨(586571959/1250000000), (4772610683/10000000000)⟩, ⟨(-728114258409163/1000000000000000), (-10975347924849/31250000000000)⟩⟩,
   [⟨⟨(55/168), (23/70)⟩, [strip275Cell0, strip275Cell1]⟩]⟩

theorem strip275Box0_checked : strip275Box0.check 17 = true := by decide +kernel

def strip275Box1 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-14969/20000), (4499/12500)⟩, (18799/100000), (89179/100000), (43631/100000), (16539/25000), (18799/100000), (14149/100000), (416380709741/350000000000), ⟨(586571959/1250000000), (192528639/400000000)⟩, ⟨(-2881961197191/8000000000000), (866186346861/5000000000000)⟩⟩,
   [⟨⟨(55/168), (367/1120)⟩, [strip275Cell2, strip275Cell4, strip275Cell7, strip275Cell8]⟩,
    ⟨⟨(367/1120), (551/1680)⟩, [strip275Cell3, strip275Cell4, strip275Cell7, strip275Cell8]⟩,
    ⟨⟨(551/1680), (27883813653139/85000000000000)⟩, [strip275Cell5, strip275Cell6, strip275Cell7, strip275Cell8]⟩,
    ⟨⟨(27883813653139/85000000000000), (44631961197191/136000000000000)⟩, [strip275Cell5, strip275Cell6, strip275Cell7, strip275Cell8, strip275Cell9]⟩,
    ⟨⟨(44631961197191/136000000000000), (23/70)⟩, [strip275Cell6, strip275Cell7, strip275Cell8, strip275Cell9]⟩]⟩

theorem strip275Box1_checked : strip275Box1.check 17 = true := by decide +kernel

def strip275Box2 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(35991/100000), (64077/50000)⟩, (12447/100000), (23251/25000), (8053/20000), (2509/4000), (12447/100000), (4741/50000), (416380709741/350000000000), ⟨(586571959/1250000000), (4774243497/10000000000)⟩, ⟨(21111311376369/125000000000000), (305919200557269/500000000000000)⟩⟩,
   [⟨⟨(55/168), (23/70)⟩, [strip275Cell10, strip275Cell11]⟩]⟩

theorem strip275Box2_checked : strip275Box2.check 17 = true := by decide +kernel

def strip275Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip275Box0, strip275Box0_checked⟩,
   ⟨strip275Box1, strip275Box1_checked⟩,
   ⟨strip275Box2, strip275Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
