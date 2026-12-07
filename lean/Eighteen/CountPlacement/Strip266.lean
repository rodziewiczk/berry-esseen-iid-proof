module

public import Eighteen.Cover.Strip266

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 0 (by decide +kernel)⟩

def strip266Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/16)⟩, strip266From0.certified 1 (by decide +kernel)⟩

def strip266Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/60), (533/1680)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 2 (by decide +kernel)⟩

def strip266Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(533/1680), (89/280)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 3 (by decide +kernel)⟩

def strip266Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(19/60), (533/1680)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 4 (by decide +kernel)⟩

def strip266Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/60), (71/224)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 5 (by decide +kernel)⟩

def strip266Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(71/224), (533/1680)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 6 (by decide +kernel)⟩

def strip266Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(533/1680), (89/280)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 7 (by decide +kernel)⟩

def strip266Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(533/1680), (1067/3360)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 8 (by decide +kernel)⟩

def strip266Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1067/3360), (89/280)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 9 (by decide +kernel)⟩

def strip266Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(19/60), (533/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip266From0.certified 10 (by decide +kernel)⟩

def strip266Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(533/1680), (89/280)⟩, ⟨(-13/16), (-3/4)⟩, strip266From0.certified 11 (by decide +kernel)⟩

def strip266Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(19/60), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From0.certified 12 (by decide +kernel)⟩

def strip266Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 13 (by decide +kernel)⟩

def strip266Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(19/60), (89/280)⟩, ⟨0, (1/4)⟩, strip266From0.certified 14 (by decide +kernel)⟩

def strip266Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(19/60), (89/280)⟩, ⟨(1/4), (1/2)⟩, strip266From0.certified 15 (by decide +kernel)⟩

def strip266Box0 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-179729/100000), (8457/6250)⟩, (17393/100000), (18153/20000), (10669/25000), (33067/50000), (17393/100000), (2517/20000), (31064973605978659625792173312742900162645601464306417/25562095869561692613577050532726238688873600000000000), ⟨(581470239/1250000000), (2379531243/5000000000)⟩, ⟨(-427670770773147/500000000000000), (20123695722051/31250000000000)⟩⟩,
   [⟨⟨(19/60), (71/224)⟩, [strip266Cell0, strip266Cell1, strip266Cell2, strip266Cell4, strip266Cell5, strip266Cell10, strip266Cell12, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(71/224), (533/1680)⟩, [strip266Cell0, strip266Cell1, strip266Cell2, strip266Cell4, strip266Cell6, strip266Cell10, strip266Cell12, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(533/1680), (1067/3360)⟩, [strip266Cell0, strip266Cell1, strip266Cell3, strip266Cell7, strip266Cell8, strip266Cell11, strip266Cell12, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(1067/3360), (89/280)⟩, [strip266Cell0, strip266Cell1, strip266Cell3, strip266Cell7, strip266Cell9, strip266Cell11, strip266Cell12, strip266Cell13, strip266Cell14, strip266Cell15]⟩]⟩

theorem strip266Box0_checked : strip266Box0.check 18 = true := by decide +kernel

def strip266Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip266Box0, strip266Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
