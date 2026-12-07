module

public import Seventeen.Cover.Strip265

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip265Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 0 (by decide +kernel)⟩

def strip265Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/4)⟩, strip265From0.certified 1 (by decide +kernel)⟩

def strip265Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/16)⟩, strip265From0.certified 2 (by decide +kernel)⟩

def strip265Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(53/168), (177/560)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 3 (by decide +kernel)⟩

def strip265Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(177/560), (19/60)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 4 (by decide +kernel)⟩

def strip265Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(53/168), (1061/3360)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 5 (by decide +kernel)⟩

def strip265Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(1061/3360), (177/560)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 6 (by decide +kernel)⟩

def strip265Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(53/168), (1061/3360)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 7 (by decide +kernel)⟩

def strip265Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1061/3360), (177/560)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 8 (by decide +kernel)⟩

def strip265Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(177/560), (1063/3360)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 9 (by decide +kernel)⟩

def strip265Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1063/3360), (19/60)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 10 (by decide +kernel)⟩

def strip265Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(177/560), (1063/3360)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 11 (by decide +kernel)⟩

def strip265Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1063/3360), (19/60)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 12 (by decide +kernel)⟩

def strip265Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(53/168), (19/60)⟩, ⟨(-13/16), (-3/4)⟩, strip265From0.certified 13 (by decide +kernel)⟩

def strip265Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(53/168), (19/60)⟩, ⟨(-3/4), (-1/2)⟩, strip265From0.certified 14 (by decide +kernel)⟩

def strip265Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 15 (by decide +kernel)⟩

def strip265Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From16.certified 0 (by decide +kernel)⟩

def strip265Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(53/168), (19/60)⟩, ⟨0, (1/2)⟩, strip265From16.certified 1 (by decide +kernel)⟩

def strip265Box0 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-78461/50000), (-75583/100000)⟩, (1663/12500), (11561/12500), (39799/100000), (63581/100000), (1663/12500), (9683/100000), (121937070917/100000000000), ⟨(4647052439/10000000000), (4735132219/10000000000)⟩, ⟨(-371523209034959/500000000000000), (-351238164496937/1000000000000000)⟩⟩,
   [⟨⟨(53/168), (19/60)⟩, [strip265Cell0, strip265Cell1]⟩]⟩

theorem strip265Box0_checked : strip265Box0.check 17 = true := by decide +kernel

def strip265Box1 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-2362/3125), (35499/100000)⟩, (16557/100000), (18133/20000), (42047/100000), (65539/100000), (16557/100000), (5973/50000), (2499133944072428529084427831778156805753167086593696293635751/2051656804777021078412760396755678514210424452326550000000000), ⟨(4647052439/10000000000), (4755294951/10000000000)⟩, ⟨(-5616003337131/15625000000000), (168808215465549/1000000000000000)⟩⟩,
   [⟨⟨(53/168), (1061/3360)⟩, [strip265Cell2, strip265Cell3, strip265Cell5, strip265Cell7, strip265Cell13, strip265Cell14, strip265Cell15]⟩,
    ⟨⟨(1061/3360), (177/560)⟩, [strip265Cell2, strip265Cell3, strip265Cell6, strip265Cell8, strip265Cell13, strip265Cell14, strip265Cell15]⟩,
    ⟨⟨(177/560), (1063/3360)⟩, [strip265Cell2, strip265Cell4, strip265Cell9, strip265Cell11, strip265Cell13, strip265Cell14, strip265Cell15]⟩,
    ⟨⟨(1063/3360), (19/60)⟩, [strip265Cell2, strip265Cell4, strip265Cell10, strip265Cell12, strip265Cell13, strip265Cell14, strip265Cell15]⟩]⟩

theorem strip265Box1_checked : strip265Box1.check 17 = true := by decide +kernel

def strip265Box2 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(17749/50000), (73291/50000)⟩, (18913/100000), (44791/50000), (9767/20000), (72547/100000), (18913/100000), (13647/100000), (42894741496787024265819410272818415297261719101773/35414145418736501157788873737582384237525000000000), ⟨(4647052439/10000000000), (1192461171/2500000000)⟩, ⟨(82480533739811/500000000000000), (87396671683761/125000000000000)⟩⟩,
   [⟨⟨(53/168), (19/60)⟩, [strip265Cell16, strip265Cell17]⟩]⟩

theorem strip265Box2_checked : strip265Box2.check 17 = true := by decide +kernel

def strip265Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip265Box0, strip265Box0_checked⟩,
   ⟨strip265Box1, strip265Box1_checked⟩,
   ⟨strip265Box2, strip265Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
