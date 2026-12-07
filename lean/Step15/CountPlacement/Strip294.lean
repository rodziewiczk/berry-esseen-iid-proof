module

public import Step15.Cover.Strip294

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 0 (by decide +kernel)⟩

def strip294Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 1 (by decide +kernel)⟩

def strip294Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(7/20), (59/168)⟩, ⟨0, (1/8)⟩, strip294From0.certified 2 (by decide +kernel)⟩

def strip294Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(7/20), (59/168)⟩, ⟨(1/8), (3/16)⟩, strip294From0.certified 3 (by decide +kernel)⟩

def strip294Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(7/20), (59/168)⟩, ⟨(3/16), (1/4)⟩, strip294From0.certified 4 (by decide +kernel)⟩

def strip294Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(7/20), (59/168)⟩, ⟨(1/4), (1/2)⟩, strip294From0.certified 5 (by decide +kernel)⟩

def strip294Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 6 (by decide +kernel)⟩

def strip294Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(7/20), (59/168)⟩, ⟨0, (1/16)⟩, strip294From0.certified 7 (by decide +kernel)⟩

def strip294Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(7/20), (589/1680)⟩, ⟨(1/16), (1/8)⟩, strip294From0.certified 8 (by decide +kernel)⟩

def strip294Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(589/1680), (59/168)⟩, ⟨(1/16), (1/8)⟩, strip294From0.certified 9 (by decide +kernel)⟩

def strip294Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(7/20), (1177/3360)⟩, ⟨(1/8), (5/32)⟩, strip294From0.certified 10 (by decide +kernel)⟩

def strip294Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1177/3360), (589/1680)⟩, ⟨(1/8), (5/32)⟩, strip294From0.certified 11 (by decide +kernel)⟩

def strip294Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(7/20), (589/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip294From0.certified 12 (by decide +kernel)⟩

def strip294Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(589/1680), (393/1120)⟩, ⟨(1/8), (5/32)⟩, strip294From0.certified 13 (by decide +kernel)⟩

def strip294Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(393/1120), (59/168)⟩, ⟨(1/8), (5/32)⟩, strip294From0.certified 14 (by decide +kernel)⟩

def strip294Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(589/1680), (59/168)⟩, ⟨(-27/32), (-13/16)⟩, strip294From0.certified 15 (by decide +kernel)⟩

def strip294Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(7/20), (59/168)⟩, ⟨(-13/16), (-3/4)⟩, strip294From16.certified 0 (by decide +kernel)⟩

def strip294Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(7/20), (59/168)⟩, ⟨(-3/4), (-1/2)⟩, strip294From16.certified 1 (by decide +kernel)⟩

def strip294Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(7/20), (59/168)⟩, ⟨0, (1/2)⟩, strip294From16.certified 2 (by decide +kernel)⟩

def strip294Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From16.certified 3 (by decide +kernel)⟩

def strip294Box0 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-75673/50000), (-7727/10000)⟩, (6621/50000), (90997/100000), (8073/20000), (30453/50000), (6621/50000), (10953/100000), (957808110673/840000000000), ⟨(4769696007/10000000000), (2432507583/5000000000)⟩, ⟨(-184075146328359/250000000000000), (-36855441046089/100000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell0]⟩]⟩

theorem strip294Box0_checked : strip294Box0.check 15 = true := by decide +kernel

def strip294Box1 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-77271/100000), (20041/50000)⟩, (2867/20000), (5637/6250), (40983/100000), (1549/2500), (2867/20000), (6117/50000), (957808110673/840000000000), ⟨(4769696007/10000000000), (2436249127/5000000000)⟩, ⟨(-188251406292417/500000000000000), (48824868754207/250000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell1, strip294Cell2, strip294Cell3, strip294Cell4, strip294Cell5]⟩]⟩

theorem strip294Box1_checked : strip294Box1.check 15 = true := by decide +kernel

def strip294Box2 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-77271/100000), (20041/50000)⟩, (15683/100000), (89353/100000), (41961/100000), (12583/20000), (15683/100000), (161/1250), (957808110673/840000000000), ⟨(4769696007/10000000000), (488171137/1000000000)⟩, ⟨(-37721471927127/100000000000000), (9783437756617/50000000000000)⟩⟩,
   [⟨⟨(7/20), (1177/3360)⟩, [strip294Cell6, strip294Cell7, strip294Cell8, strip294Cell10, strip294Cell12, strip294Cell16, strip294Cell17]⟩,
    ⟨⟨(1177/3360), (589/1680)⟩, [strip294Cell6, strip294Cell7, strip294Cell8, strip294Cell11, strip294Cell12, strip294Cell16, strip294Cell17]⟩,
    ⟨⟨(589/1680), (393/1120)⟩, [strip294Cell6, strip294Cell7, strip294Cell9, strip294Cell13, strip294Cell15, strip294Cell16, strip294Cell17]⟩,
    ⟨⟨(393/1120), (59/168)⟩, [strip294Cell6, strip294Cell7, strip294Cell9, strip294Cell14, strip294Cell15, strip294Cell16, strip294Cell17]⟩]⟩

theorem strip294Box2_checked : strip294Box2.check 15 = true := by decide +kernel

def strip294Box3 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(40081/100000), (111399/100000)⟩, (4723/50000), (18699/20000), (36317/100000), (14159/25000), (4723/50000), (1977/25000), (957808110673/840000000000), ⟨(4769696007/10000000000), (4838936443/10000000000)⟩, ⟨(191174185656567/1000000000000000), (539052680813757/1000000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell18, strip294Cell19]⟩]⟩

theorem strip294Box3_checked : strip294Box3.check 15 = true := by decide +kernel

def strip294Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip294Box0, strip294Box0_checked⟩,
   ⟨strip294Box1, strip294Box1_checked⟩,
   ⟨strip294Box2, strip294Box2_checked⟩,
   ⟨strip294Box3, strip294Box3_checked⟩]

end Sharp.Step15.CountPlacement
