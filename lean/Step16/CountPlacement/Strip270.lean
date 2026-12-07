module

public import Step16.Cover.Strip270

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip270Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(9/28), (271/840)⟩, ⟨(1/4), (1/2)⟩, strip270From0.certified 0 (by decide +kernel)⟩

def strip270Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 1 (by decide +kernel)⟩

def strip270Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 2 (by decide +kernel)⟩

def strip270Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(9/28), (541/1680)⟩, ⟨0, (1/16)⟩, strip270From0.certified 3 (by decide +kernel)⟩

def strip270Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(541/1680), (271/840)⟩, ⟨0, (1/16)⟩, strip270From0.certified 4 (by decide +kernel)⟩

def strip270Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(9/28), (541/1680)⟩, ⟨(1/16), (1/8)⟩, strip270From0.certified 5 (by decide +kernel)⟩

def strip270Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(541/1680), (271/840)⟩, ⟨(1/16), (1/8)⟩, strip270From0.certified 6 (by decide +kernel)⟩

def strip270Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(9/28), (541/1680)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 7 (by decide +kernel)⟩

def strip270Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(541/1680), (361/1120)⟩, ⟨(1/8), (5/32)⟩, strip270From0.certified 8 (by decide +kernel)⟩

def strip270Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(361/1120), (271/840)⟩, ⟨(1/8), (5/32)⟩, strip270From0.certified 9 (by decide +kernel)⟩

def strip270Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(541/1680), (361/1120)⟩, ⟨(5/32), (3/16)⟩, strip270From0.certified 10 (by decide +kernel)⟩

def strip270Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(361/1120), (271/840)⟩, ⟨(5/32), (3/16)⟩, strip270From0.certified 11 (by decide +kernel)⟩

def strip270Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(9/28), (541/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 12 (by decide +kernel)⟩

def strip270Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(541/1680), (271/840)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 13 (by decide +kernel)⟩

def strip270Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(9/28), (271/840)⟩, ⟨(-3/4), (-1/2)⟩, strip270From0.certified 14 (by decide +kernel)⟩

def strip270Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(9/28), (271/840)⟩, ⟨0, (1/2)⟩, strip270From0.certified 15 (by decide +kernel)⟩

def strip270Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From16.certified 0 (by decide +kernel)⟩

def strip270Box0 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-158519/100000), (-3839/5000)⟩, (473/3125), (90867/100000), (2643/6250), (65743/100000), (473/3125), (2799/25000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (2387446323/5000000000)⟩, ⟨(-378455603675637/500000000000000), (-4482271351063/12500000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell0, strip270Cell1]⟩]⟩

theorem strip270Box0_checked : strip270Box0.check 16 = true := by decide +kernel

def strip270Box1 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-76781/100000), (36433/100000)⟩, (9287/50000), (2773/3125), (44803/100000), (17017/25000), (9287/50000), (13729/100000), (23604219990283022973477515904729083142643844615489093664129019/19610969345168670659349725544068188225603389464217960000000000), ⟨(1167562217/2500000000), (2398670193/5000000000)⟩, ⟨(-184172296088733/500000000000000), (87390751141569/500000000000000)⟩⟩,
   [⟨⟨(9/28), (541/1680)⟩, [strip270Cell2, strip270Cell3, strip270Cell5, strip270Cell7, strip270Cell12, strip270Cell14]⟩,
    ⟨⟨(541/1680), (361/1120)⟩, [strip270Cell2, strip270Cell4, strip270Cell6, strip270Cell8, strip270Cell10, strip270Cell13, strip270Cell14]⟩,
    ⟨⟨(361/1120), (271/840)⟩, [strip270Cell2, strip270Cell4, strip270Cell6, strip270Cell9, strip270Cell11, strip270Cell13, strip270Cell14]⟩]⟩

theorem strip270Box1_checked : strip270Box1.check 16 = true := by decide +kernel

def strip270Box2 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(2277/6250), (1519/1250)⟩, (11511/100000), (92989/100000), (38413/100000), (61823/100000), (11511/100000), (8617/100000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (2375554529/5000000000)⟩, ⟨(2658539168109/15625000000000), (3608467329551/6250000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell15, strip270Cell16]⟩]⟩

theorem strip270Box2_checked : strip270Box2.check 16 = true := by decide +kernel

def strip270Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip270Box0, strip270Box0_checked⟩,
   ⟨strip270Box1, strip270Box1_checked⟩,
   ⟨strip270Box2, strip270Box2_checked⟩]

end Sharp.Step16.CountPlacement
