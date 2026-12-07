module

public import Step16.Cover.Strip254

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip254Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(127/420), (17/56)⟩, ⟨0, (1/8)⟩, strip254From0.certified 0 (by decide +kernel)⟩

def strip254Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 1 (by decide +kernel)⟩

def strip254Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (3/16)⟩, strip254From0.certified 2 (by decide +kernel)⟩

def strip254Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(127/420), (509/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip254From0.certified 3 (by decide +kernel)⟩

def strip254Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(509/1680), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From0.certified 4 (by decide +kernel)⟩

def strip254Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From0.certified 5 (by decide +kernel)⟩

def strip254Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(2427494667841107/8000000000000000), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 6 (by decide +kernel)⟩

def strip254Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(127/420), (17/56)⟩, ⟨(-5/8), (-1/2)⟩, strip254From0.certified 7 (by decide +kernel)⟩

def strip254Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), (-3/8)⟩, strip254From0.certified 8 (by decide +kernel)⟩

def strip254Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/8), (-1/4)⟩, strip254From0.certified 9 (by decide +kernel)⟩

def strip254Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/4), 0⟩, strip254From0.certified 10 (by decide +kernel)⟩

def strip254Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/8)⟩, strip254From0.certified 11 (by decide +kernel)⟩

def strip254Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/4)⟩, strip254From0.certified 12 (by decide +kernel)⟩

def strip254Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(127/420), (17/56)⟩, ⟨(1/4), (1/2)⟩, strip254From0.certified 13 (by decide +kernel)⟩

def strip254Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(606258778733441/2000000000000000), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 14 (by decide +kernel)⟩

def strip254Box0 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (4661/25000), (44581/50000), (11769/25000), (72289/100000), (4661/25000), (12681/100000), (1417349571797432238608350896165095222044499482693778319310967/1137741924373019748279303789020205404325346552046607500000000), ⟨(2296446777/5000000000), (2361505433/5000000000)⟩, ⟨(-194911573923521/250000000000000), (-177494667841107/500000000000000)⟩⟩,
   [⟨⟨(127/420), (509/1680)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell5]⟩,
    ⟨⟨(509/1680), (2427494667841107/8000000000000000)⟩, [strip254Cell0, strip254Cell2, strip254Cell4, strip254Cell5]⟩,
    ⟨⟨(2427494667841107/8000000000000000), (17/56)⟩, [strip254Cell0, strip254Cell2, strip254Cell4, strip254Cell5, strip254Cell6]⟩]⟩

theorem strip254Box0_checked : strip254Box0.check 16 = true := by decide +kernel

def strip254Box1 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-19323/25000), (36093/100000)⟩, (11033/50000), (43497/50000), (49711/100000), (74277/100000), (11033/50000), (381/2500), (2740528316836824044596847212060046186898827303153265112661/2203444184290209319181519007418848129578134307417812500000), ⟨(2296446777/5000000000), (237279933/500000000)⟩, ⟨(-4584960145359/12500000000000), (8564144621769/50000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell7, strip254Cell8, strip254Cell9, strip254Cell10, strip254Cell11]⟩]⟩

theorem strip254Box1_checked : strip254Box1.check 16 = true := by decide +kernel

def strip254Box2 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(9023/25000), (69143/50000)⟩, (15159/100000), (91201/100000), (2173/5000), (4279/6250), (15159/100000), (10361/100000), (58584251300079910858379984813656813043891865934487/46895701638263559602262962866315895878065312500000), ⟨(2296446777/5000000000), (1174973913/2500000000)⟩, ⟨(20720839268871/125000000000000), (81241221266559/125000000000000)⟩⟩,
   [⟨⟨(127/420), (606258778733441/2000000000000000)⟩, [strip254Cell12, strip254Cell13]⟩,
    ⟨⟨(606258778733441/2000000000000000), (17/56)⟩, [strip254Cell12, strip254Cell13, strip254Cell14]⟩]⟩

theorem strip254Box2_checked : strip254Box2.check 16 = true := by decide +kernel

def strip254Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip254Box0, strip254Box0_checked⟩,
   ⟨strip254Box1, strip254Box1_checked⟩,
   ⟨strip254Box2, strip254Box2_checked⟩]

end Sharp.Step16.CountPlacement
