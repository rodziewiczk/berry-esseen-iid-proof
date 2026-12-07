module

public import Step15.Cover.Strip296

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip296Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 0 (by decide +kernel)⟩

def strip296Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 1 (by decide +kernel)⟩

def strip296Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(37/105), (99/280)⟩, ⟨0, (1/8)⟩, strip296From0.certified 2 (by decide +kernel)⟩

def strip296Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(37/105), (99/280)⟩, ⟨(1/8), (3/16)⟩, strip296From0.certified 3 (by decide +kernel)⟩

def strip296Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/105), (99/280)⟩, ⟨(3/16), (1/4)⟩, strip296From0.certified 4 (by decide +kernel)⟩

def strip296Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(37/105), (99/280)⟩, ⟨(1/4), (1/2)⟩, strip296From0.certified 5 (by decide +kernel)⟩

def strip296Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(1325692108663217/3750000000000000), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 6 (by decide +kernel)⟩

def strip296Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 7 (by decide +kernel)⟩

def strip296Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(37/105), (99/280)⟩, ⟨0, (1/8)⟩, strip296From0.certified 8 (by decide +kernel)⟩

def strip296Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(37/105), (593/1680)⟩, ⟨(1/8), (5/32)⟩, strip296From0.certified 9 (by decide +kernel)⟩

def strip296Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(37/105), (593/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip296From0.certified 10 (by decide +kernel)⟩

def strip296Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(593/1680), (99/280)⟩, ⟨(1/8), (5/32)⟩, strip296From0.certified 11 (by decide +kernel)⟩

def strip296Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(593/1680), (99/280)⟩, ⟨(-27/32), (-13/16)⟩, strip296From0.certified 12 (by decide +kernel)⟩

def strip296Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(37/105), (99/280)⟩, ⟨(-13/16), (-3/4)⟩, strip296From0.certified 13 (by decide +kernel)⟩

def strip296Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(37/105), (99/280)⟩, ⟨(-3/4), (-1/2)⟩, strip296From0.certified 14 (by decide +kernel)⟩

def strip296Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(53024684184473/150000000000000), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 15 (by decide +kernel)⟩

def strip296Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(37/105), (99/280)⟩, ⟨0, (1/2)⟩, strip296From16.certified 0 (by decide +kernel)⟩

def strip296Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From16.certified 1 (by decide +kernel)⟩

def strip296Box0 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-75673/50000), (-76753/100000)⟩, (6493/50000), (91127/100000), (40051/100000), (15071/25000), (6493/50000), (2711/25000), (198721638779/175000000000), ⟨(4777118553/10000000000), (4870482593/10000000000)⟩, ⟨(-368564029260089/500000000000000), (-366658180298409/1000000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell0]⟩]⟩

theorem strip296Box0_checked : strip296Box0.check 15 = true := by decide +kernel

def strip296Box1 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-38377/50000), (40427/100000)⟩, (14189/100000), (361/400), (10177/25000), (7687/12500), (14189/100000), (2439/20000), (198721638779/175000000000), ⟨(4777118553/10000000000), (1219677229/2500000000)⟩, ⟨(-46807553017333/125000000000000), (49307891336783/250000000000000)⟩⟩,
   [⟨⟨(37/105), (1325692108663217/3750000000000000)⟩, [strip296Cell1, strip296Cell2, strip296Cell3, strip296Cell4, strip296Cell5]⟩,
    ⟨⟨(1325692108663217/3750000000000000), (99/280)⟩, [strip296Cell1, strip296Cell2, strip296Cell3, strip296Cell4, strip296Cell5, strip296Cell6]⟩]⟩

theorem strip296Box1_checked : strip296Box1.check 15 = true := by decide +kernel

def strip296Box2 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-38377/50000), (40427/100000)⟩, (3819/25000), (44793/50000), (20741/50000), (2487/4000), (3819/25000), (6333/50000), (198721638779/175000000000), ⟨(4777118553/10000000000), (48861301/100000000)⟩, ⟨(-1875150148477/5000000000000), (1975315815527/10000000000000)⟩⟩,
   [⟨⟨(37/105), (593/1680)⟩, [strip296Cell7, strip296Cell8, strip296Cell9, strip296Cell10, strip296Cell13, strip296Cell14]⟩,
    ⟨⟨(593/1680), (53024684184473/150000000000000)⟩, [strip296Cell7, strip296Cell8, strip296Cell11, strip296Cell12, strip296Cell13, strip296Cell14]⟩,
    ⟨⟨(53024684184473/150000000000000), (99/280)⟩, [strip296Cell7, strip296Cell8, strip296Cell11, strip296Cell12, strip296Cell13, strip296Cell14, strip296Cell15]⟩]⟩

theorem strip296Box2_checked : strip296Box2.check 15 = true := by decide +kernel

def strip296Box3 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(20213/50000), (54933/50000)⟩, (9107/100000), (93691/100000), (35923/100000), (27961/50000), (9107/100000), (7703/100000), (198721638779/175000000000), ⟨(4777118553/10000000000), (2421931083/5000000000)⟩, ⟨(96559897311789/500000000000000), (133043940182439/250000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell16, strip296Cell17]⟩]⟩

theorem strip296Box3_checked : strip296Box3.check 15 = true := by decide +kernel

def strip296Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip296Box0, strip296Box0_checked⟩,
   ⟨strip296Box1, strip296Box1_checked⟩,
   ⟨strip296Box2, strip296Box2_checked⟩,
   ⟨strip296Box3, strip296Box3_checked⟩]

end Sharp.Step15.CountPlacement
