module

public import Step15.Cover.Strip297

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip297Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 0 (by decide +kernel)⟩

def strip297Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 1 (by decide +kernel)⟩

def strip297Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(99/280), (149/420)⟩, ⟨0, (1/8)⟩, strip297From0.certified 2 (by decide +kernel)⟩

def strip297Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(99/280), (149/420)⟩, ⟨(1/8), (3/16)⟩, strip297From0.certified 3 (by decide +kernel)⟩

def strip297Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(99/280), (149/420)⟩, ⟨(3/16), (1/4)⟩, strip297From0.certified 4 (by decide +kernel)⟩

def strip297Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(99/280), (149/420)⟩, ⟨(1/4), (1/2)⟩, strip297From0.certified 5 (by decide +kernel)⟩

def strip297Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 6 (by decide +kernel)⟩

def strip297Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 7 (by decide +kernel)⟩

def strip297Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(99/280), (149/420)⟩, ⟨0, (1/8)⟩, strip297From0.certified 8 (by decide +kernel)⟩

def strip297Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(99/280), (17/48)⟩, ⟨(1/8), (5/32)⟩, strip297From0.certified 9 (by decide +kernel)⟩

def strip297Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(99/280), (17/48)⟩, ⟨(-27/32), (-13/16)⟩, strip297From0.certified 10 (by decide +kernel)⟩

def strip297Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(17/48), (149/420)⟩, ⟨(1/8), (5/32)⟩, strip297From0.certified 11 (by decide +kernel)⟩

def strip297Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(17/48), (149/420)⟩, ⟨(-27/32), (-13/16)⟩, strip297From0.certified 12 (by decide +kernel)⟩

def strip297Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(99/280), (149/420)⟩, ⟨(-13/16), (-3/4)⟩, strip297From0.certified 13 (by decide +kernel)⟩

def strip297Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(99/280), (149/420)⟩, ⟨(-3/4), (-1/2)⟩, strip297From0.certified 14 (by decide +kernel)⟩

def strip297Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 15 (by decide +kernel)⟩

def strip297Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(99/280), (2653366072858693/7500000000000000)⟩, ⟨0, (1/2)⟩, strip297From16.certified 0 (by decide +kernel)⟩

def strip297Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From16.certified 1 (by decide +kernel)⟩

def strip297Box0 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-75673/50000), (-76753/100000)⟩, (12781/100000), (45623/50000), (39819/100000), (59871/100000), (12781/100000), (5359/50000), (297475283369/262500000000), ⟨(4780781039/10000000000), (243632183/500000000)⟩, ⟨(-18436378184159/25000000000000), (-366939287086367/1000000000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell0]⟩]⟩

theorem strip297Box0_checked : strip297Box0.check 15 = true := by decide +kernel

def strip297Box1 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-38377/50000), (40427/100000)⟩, (281/2000), (90323/100000), (40593/100000), (30591/50000), (281/2000), (2427/20000), (297475283369/262500000000), ⟨(4780781039/10000000000), (244065853/500000000)⟩, ⟨(-9366515240581/25000000000000), (9866850239231/50000000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell1, strip297Cell2, strip297Cell3, strip297Cell4, strip297Cell5, strip297Cell6]⟩]⟩

theorem strip297Box1_checked : strip297Box1.check 15 = true := by decide +kernel

def strip297Box2 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-38377/50000), (40427/100000)⟩, (15009/100000), (89743/100000), (20597/50000), (61717/100000), (15009/100000), (391/3125), (297475283369/262500000000), ⟨(4780781039/10000000000), (1221965363/2500000000)⟩, ⟨(-46895364735851/125000000000000), (49400393730001/250000000000000)⟩⟩,
   [⟨⟨(99/280), (17/48)⟩, [strip297Cell7, strip297Cell8, strip297Cell9, strip297Cell10, strip297Cell13, strip297Cell14, strip297Cell15]⟩,
    ⟨⟨(17/48), (149/420)⟩, [strip297Cell7, strip297Cell8, strip297Cell11, strip297Cell12, strip297Cell13, strip297Cell14, strip297Cell15]⟩]⟩

theorem strip297Box2_checked : strip297Box2.check 15 = true := by decide +kernel

def strip297Box3 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(20213/50000), (109173/100000)⟩, (8967/100000), (9377/10000), (8933/25000), (55603/100000), (8967/100000), (1523/20000), (297475283369/262500000000), ⟨(4780781039/10000000000), (969296437/2000000000)⟩, ⟨(96633927141307/500000000000000), (105820999916601/200000000000000)⟩⟩,
   [⟨⟨(99/280), (2653366072858693/7500000000000000)⟩, [strip297Cell16, strip297Cell17]⟩,
    ⟨⟨(2653366072858693/7500000000000000), (149/420)⟩, [strip297Cell17]⟩]⟩

theorem strip297Box3_checked : strip297Box3.check 15 = true := by decide +kernel

def strip297Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip297Box0, strip297Box0_checked⟩,
   ⟨strip297Box1, strip297Box1_checked⟩,
   ⟨strip297Box2, strip297Box2_checked⟩,
   ⟨strip297Box3, strip297Box3_checked⟩]

end Sharp.Step15.CountPlacement
