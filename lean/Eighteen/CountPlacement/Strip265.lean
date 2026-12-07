module

public import Eighteen.Cover.Strip265

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip265Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 0 (by decide +kernel)⟩

def strip265Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/16)⟩, strip265From0.certified 1 (by decide +kernel)⟩

def strip265Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(53/168), (177/560)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 2 (by decide +kernel)⟩

def strip265Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(177/560), (19/60)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 3 (by decide +kernel)⟩

def strip265Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(53/168), (1061/3360)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 4 (by decide +kernel)⟩

def strip265Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1061/3360), (177/560)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 5 (by decide +kernel)⟩

def strip265Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(53/168), (1061/3360)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 6 (by decide +kernel)⟩

def strip265Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1061/3360), (177/560)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 7 (by decide +kernel)⟩

def strip265Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(177/560), (19/60)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 8 (by decide +kernel)⟩

def strip265Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(177/560), (1063/3360)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 9 (by decide +kernel)⟩

def strip265Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1063/3360), (19/60)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 10 (by decide +kernel)⟩

def strip265Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(53/168), (177/560)⟩, ⟨(-13/16), (-3/4)⟩, strip265From0.certified 11 (by decide +kernel)⟩

def strip265Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(177/560), (19/60)⟩, ⟨(-13/16), (-3/4)⟩, strip265From0.certified 12 (by decide +kernel)⟩

def strip265Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(53/168), (19/60)⟩, ⟨(-3/4), (-1/2)⟩, strip265From0.certified 13 (by decide +kernel)⟩

def strip265Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 14 (by decide +kernel)⟩

def strip265Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(53/168), (19/60)⟩, ⟨0, (1/4)⟩, strip265From0.certified 15 (by decide +kernel)⟩

def strip265Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(53/168), (19/60)⟩, ⟨(1/4), (1/2)⟩, strip265From16.certified 0 (by decide +kernel)⟩

def strip265Box0 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-7259/4000), (136717/100000)⟩, (71/400), (90601/100000), (43107/100000), (66659/100000), (71/400), (12767/100000), (109676988692297523699775798449938144417935868231/90070129795994531129009545304515695932812500000), ⟨(4647052439/10000000000), (2378287199/5000000000)⟩, ⟨(-17263986777541/20000000000000), (325152290985683/500000000000000)⟩⟩,
   [⟨⟨(53/168), (1061/3360)⟩, [strip265Cell0, strip265Cell1, strip265Cell2, strip265Cell4, strip265Cell6, strip265Cell11, strip265Cell13, strip265Cell14, strip265Cell15, strip265Cell16]⟩,
    ⟨⟨(1061/3360), (177/560)⟩, [strip265Cell0, strip265Cell1, strip265Cell2, strip265Cell5, strip265Cell7, strip265Cell11, strip265Cell13, strip265Cell14, strip265Cell15, strip265Cell16]⟩,
    ⟨⟨(177/560), (1063/3360)⟩, [strip265Cell0, strip265Cell1, strip265Cell3, strip265Cell8, strip265Cell9, strip265Cell12, strip265Cell13, strip265Cell14, strip265Cell15, strip265Cell16]⟩,
    ⟨⟨(1063/3360), (19/60)⟩, [strip265Cell0, strip265Cell1, strip265Cell3, strip265Cell8, strip265Cell10, strip265Cell12, strip265Cell13, strip265Cell14, strip265Cell15, strip265Cell16]⟩]⟩

theorem strip265Box0_checked : strip265Box0.check 18 = true := by decide +kernel

def strip265Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip265Box0, strip265Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
