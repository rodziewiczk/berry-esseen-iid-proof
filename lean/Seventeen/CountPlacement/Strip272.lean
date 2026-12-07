module

public import Seventeen.Cover.Strip272

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip272Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 0 (by decide +kernel)⟩

def strip272Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/4)⟩, strip272From0.certified 1 (by decide +kernel)⟩

def strip272Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(34/105), (109/336)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 2 (by decide +kernel)⟩

def strip272Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(34/105), (363/1120)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 3 (by decide +kernel)⟩

def strip272Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(363/1120), (109/336)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 4 (by decide +kernel)⟩

def strip272Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(109/336), (2758037291240617/8500000000000000)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 5 (by decide +kernel)⟩

def strip272Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(109/336), (1091/3360)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 6 (by decide +kernel)⟩

def strip272Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1091/3360), (13/40)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 7 (by decide +kernel)⟩

def strip272Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(34/105), (13/40)⟩, ⟨(-13/16), (-3/4)⟩, strip272From0.certified 8 (by decide +kernel)⟩

def strip272Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(34/105), (13/40)⟩, ⟨(-3/4), (-1/2)⟩, strip272From0.certified 9 (by decide +kernel)⟩

def strip272Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 10 (by decide +kernel)⟩

def strip272Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(34/105), (13/40)⟩, ⟨(-1/2), (-1/4)⟩, strip272From0.certified 11 (by decide +kernel)⟩

def strip272Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(34/105), (13/40)⟩, ⟨(-1/4), 0⟩, strip272From0.certified 12 (by decide +kernel)⟩

def strip272Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(34/105), (13/40)⟩, ⟨0, (1/4)⟩, strip272From0.certified 13 (by decide +kernel)⟩

def strip272Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(34/105), (13/40)⟩, ⟨(1/4), (1/2)⟩, strip272From0.certified 14 (by decide +kernel)⟩

def strip272Box0 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-19299/12500), (-18817/25000)⟩, (12529/100000), (92791/100000), (9663/25000), (1926/3125), (12529/100000), (9457/100000), (239658470183/200000000000), ⟨(1169820809/2500000000), (29761093/62500000)⟩, ⟨(-574359333807/781250000000), (-22012518162953/62500000000000)⟩⟩,
   [⟨⟨(34/105), (13/40)⟩, [strip272Cell0, strip272Cell1]⟩]⟩

theorem strip272Box0_checked : strip272Box0.check 17 = true := by decide +kernel

def strip272Box1 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-75269/100000), (35709/100000)⟩, (15569/100000), (91063/100000), (2031/5000), (397/625), (15569/100000), (727/6250), (239658470183/200000000000), ⟨(1169820809/2500000000), (2390257493/5000000000)⟩, ⟨(-179912291240617/500000000000000), (85353704817537/500000000000000)⟩⟩,
   [⟨⟨(34/105), (363/1120)⟩, [strip272Cell2, strip272Cell3, strip272Cell8, strip272Cell9, strip272Cell10]⟩,
    ⟨⟨(363/1120), (109/336)⟩, [strip272Cell2, strip272Cell4, strip272Cell8, strip272Cell9, strip272Cell10]⟩,
    ⟨⟨(109/336), (2758037291240617/8500000000000000)⟩, [strip272Cell5, strip272Cell6, strip272Cell8, strip272Cell9, strip272Cell10]⟩,
    ⟨⟨(2758037291240617/8500000000000000), (1091/3360)⟩, [strip272Cell6, strip272Cell8, strip272Cell9, strip272Cell10]⟩,
    ⟨⟨(1091/3360), (13/40)⟩, [strip272Cell7, strip272Cell8, strip272Cell9, strip272Cell10]⟩]⟩

theorem strip272Box1_checked : strip272Box1.check 17 = true := by decide +kernel

def strip272Box2 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(8927/25000), (179271/100000)⟩, (21641/100000), (17557/20000), (1622/3125), (75809/100000), (21641/100000), (4041/25000), (506671420760594633225533683176352161444173024704043/425533671048812109082211666040706702506700000000000), ⟨(1169820809/2500000000), (4817727681/10000000000)⟩, ⟨(10442990361943/62500000000000), (863678859100551/1000000000000000)⟩⟩,
   [⟨⟨(34/105), (13/40)⟩, [strip272Cell11, strip272Cell12, strip272Cell13, strip272Cell14]⟩]⟩

theorem strip272Box2_checked : strip272Box2.check 17 = true := by decide +kernel

def strip272Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip272Box0, strip272Box0_checked⟩,
   ⟨strip272Box1, strip272Box1_checked⟩,
   ⟨strip272Box2, strip272Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
