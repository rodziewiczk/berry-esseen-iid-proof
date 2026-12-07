module

public import Step16.Cover.Strip272

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip272Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(34/105), (13/40)⟩, ⟨(1/4), (1/2)⟩, strip272From0.certified 0 (by decide +kernel)⟩

def strip272Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 1 (by decide +kernel)⟩

def strip272Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 2 (by decide +kernel)⟩

def strip272Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/16)⟩, strip272From0.certified 3 (by decide +kernel)⟩

def strip272Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(34/105), (109/336)⟩, ⟨(1/16), (3/32)⟩, strip272From0.certified 4 (by decide +kernel)⟩

def strip272Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(34/105), (363/1120)⟩, ⟨(3/32), (1/8)⟩, strip272From0.certified 5 (by decide +kernel)⟩

def strip272Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(363/1120), (109/336)⟩, ⟨(3/32), (1/8)⟩, strip272From0.certified 6 (by decide +kernel)⟩

def strip272Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(109/336), (1091/3360)⟩, ⟨(1/16), (3/32)⟩, strip272From0.certified 7 (by decide +kernel)⟩

def strip272Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1091/3360), (13/40)⟩, ⟨(1/16), (3/32)⟩, strip272From0.certified 8 (by decide +kernel)⟩

def strip272Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(109/336), (1091/3360)⟩, ⟨(3/32), (1/8)⟩, strip272From0.certified 9 (by decide +kernel)⟩

def strip272Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1091/3360), (13/40)⟩, ⟨(3/32), (1/8)⟩, strip272From0.certified 10 (by decide +kernel)⟩

def strip272Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(34/105), (363/1120)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 11 (by decide +kernel)⟩

def strip272Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(363/1120), (109/336)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 12 (by decide +kernel)⟩

def strip272Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(34/105), (363/1120)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 13 (by decide +kernel)⟩

def strip272Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(363/1120), (109/336)⟩, ⟨(5/32), (3/16)⟩, strip272From0.certified 14 (by decide +kernel)⟩

def strip272Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(109/336), (1091/3360)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 15 (by decide +kernel)⟩

def strip272Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(1091/3360), (13/40)⟩, ⟨(1/8), (5/32)⟩, strip272From16.certified 0 (by decide +kernel)⟩

def strip272Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(109/336), (1091/3360)⟩, ⟨(5/32), (3/16)⟩, strip272From16.certified 1 (by decide +kernel)⟩

def strip272Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1091/3360), (13/40)⟩, ⟨(5/32), (3/16)⟩, strip272From16.certified 2 (by decide +kernel)⟩

def strip272Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(34/105), (109/336)⟩, ⟨(-13/16), (-3/4)⟩, strip272From16.certified 3 (by decide +kernel)⟩

def strip272Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(109/336), (13/40)⟩, ⟨(-13/16), (-3/4)⟩, strip272From16.certified 4 (by decide +kernel)⟩

def strip272Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(34/105), (13/40)⟩, ⟨(-3/4), (-1/2)⟩, strip272From16.certified 5 (by decide +kernel)⟩

def strip272Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/2)⟩, strip272From16.certified 6 (by decide +kernel)⟩

def strip272Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From16.certified 7 (by decide +kernel)⟩

def strip272Box0 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-78823/50000), (-3839/5000)⟩, (149/1000), (45483/50000), (41947/100000), (65103/100000), (149/1000), (11131/100000), (239658470183/200000000000), ⟨(1169820809/2500000000), (1195532047/2500000000)⟩, ⟨(-94235422540681/125000000000000), (-4490942085751/12500000000000)⟩⟩,
   [⟨⟨(34/105), (13/40)⟩, [strip272Cell0, strip272Cell1]⟩]⟩

theorem strip272Box0_checked : strip272Box0.check 16 = true := by decide +kernel

def strip272Box1 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-76781/100000), (36433/100000)⟩, (18039/100000), (5563/6250), (1381/3125), (16823/25000), (18039/100000), (6753/50000), (239658470183/200000000000), ⟨(1169820809/2500000000), (2401298477/5000000000)⟩, ⟨(-184374098362537/500000000000000), (87486507412541/500000000000000)⟩⟩,
   [⟨⟨(34/105), (363/1120)⟩, [strip272Cell2, strip272Cell3, strip272Cell4, strip272Cell5, strip272Cell11, strip272Cell13, strip272Cell19, strip272Cell21]⟩,
    ⟨⟨(363/1120), (109/336)⟩, [strip272Cell2, strip272Cell3, strip272Cell4, strip272Cell6, strip272Cell12, strip272Cell14, strip272Cell19, strip272Cell21]⟩,
    ⟨⟨(109/336), (1091/3360)⟩, [strip272Cell2, strip272Cell3, strip272Cell7, strip272Cell9, strip272Cell15, strip272Cell17, strip272Cell20, strip272Cell21]⟩,
    ⟨⟨(1091/3360), (13/40)⟩, [strip272Cell2, strip272Cell3, strip272Cell8, strip272Cell10, strip272Cell16, strip272Cell18, strip272Cell20, strip272Cell21]⟩]⟩

theorem strip272Box1_checked : strip272Box1.check 16 = true := by decide +kernel

def strip272Box2 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(2277/6250), (120087/100000)⟩, (11219/100000), (149/160), (19023/50000), (61217/100000), (11219/100000), (8491/100000), (239658470183/200000000000), ⟨(1169820809/2500000000), (4758012979/10000000000)⟩, ⟨(2663681982093/15625000000000), (571375504609173/1000000000000000)⟩⟩,
   [⟨⟨(34/105), (13/40)⟩, [strip272Cell22, strip272Cell23]⟩]⟩

theorem strip272Box2_checked : strip272Box2.check 16 = true := by decide +kernel

def strip272Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip272Box0, strip272Box0_checked⟩,
   ⟨strip272Box1, strip272Box1_checked⟩,
   ⟨strip272Box2, strip272Box2_checked⟩]

end Sharp.Step16.CountPlacement
