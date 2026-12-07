module

public import Seventeen.Cover.Strip227

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip227Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From0.certified 0 (by decide +kernel)⟩

def strip227Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From0.certified 1 (by decide +kernel)⟩

def strip227Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(227/840), (19/70)⟩, ⟨(1/8), (3/16)⟩, strip227From0.certified 2 (by decide +kernel)⟩

def strip227Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(227/840), (13/48)⟩, ⟨(-13/16), (-3/4)⟩, strip227From0.certified 3 (by decide +kernel)⟩

def strip227Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(13/48), (19/70)⟩, ⟨(-13/16), (-3/4)⟩, strip227From0.certified 4 (by decide +kernel)⟩

def strip227Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(27034787048241/100000000000000), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From0.certified 5 (by decide +kernel)⟩

def strip227Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(227/840), (9662117481118913/35700000000000000)⟩, ⟨(-49/64), (-3/4)⟩, strip227From0.certified 6 (by decide +kernel)⟩

def strip227Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(9662117481118913/35700000000000000), (230398451481853/850000000000000)⟩, ⟨(-49/64), (-3/4)⟩, strip227From0.certified 7 (by decide +kernel)⟩

def strip227Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(227/840), (13/48)⟩, ⟨(-3/4), (-11/16)⟩, strip227From0.certified 8 (by decide +kernel)⟩

def strip227Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(13/48), (19/70)⟩, ⟨(-3/4), (-11/16)⟩, strip227From0.certified 9 (by decide +kernel)⟩

def strip227Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(227/840), (19/70)⟩, ⟨(-11/16), (-5/8)⟩, strip227From0.certified 10 (by decide +kernel)⟩

def strip227Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(227/840), (19/70)⟩, ⟨(-5/8), (-1/2)⟩, strip227From0.certified 11 (by decide +kernel)⟩

def strip227Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-1/4)⟩, strip227From0.certified 12 (by decide +kernel)⟩

def strip227Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From0.certified 13 (by decide +kernel)⟩

def strip227Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From0.certified 14 (by decide +kernel)⟩

def strip227Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(227/840), (19/70)⟩, ⟨0, (1/2)⟩, strip227From0.certified 15 (by decide +kernel)⟩

def strip227Box0 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-42633/25000), (-38947/50000)⟩, (3753/20000), (45189/50000), (24673/50000), (76091/100000), (3753/20000), (2227/20000), (151908376535499924053557783774235247273372626108451181212557/113776848849312521508153767985183245000976714893420000000000), ⟨(888165451/2000000000), (4569390959/10000000000)⟩, ⟨(-194806844755047/250000000000000), (-34591379820097/100000000000000)⟩⟩,
   [⟨⟨(227/840), (27034787048241/100000000000000)⟩, [strip227Cell0, strip227Cell1, strip227Cell2, strip227Cell3]⟩,
    ⟨⟨(27034787048241/100000000000000), (13/48)⟩, [strip227Cell0, strip227Cell1, strip227Cell2, strip227Cell3, strip227Cell5]⟩,
    ⟨⟨(13/48), (19/70)⟩, [strip227Cell0, strip227Cell1, strip227Cell2, strip227Cell4, strip227Cell5]⟩]⟩

theorem strip227Box0_checked : strip227Box0.check 17 = true := by decide +kernel

def strip227Box1 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-15579/20000), (33959/100000)⟩, (11419/50000), (17619/20000), (13143/25000), (15557/20000), (11419/50000), (861/6250), (67536807111852682622040438973832202291055206324413645971417/50787148963083869095331632206113844952810627870013750000000), ⟨(888165451/2000000000), (1148883207/2500000000)⟩, ⟨(-17898451481853/50000000000000), (39014924826513/250000000000000)⟩⟩,
   [⟨⟨(227/840), (9662117481118913/35700000000000000)⟩, [strip227Cell6, strip227Cell8, strip227Cell10, strip227Cell11, strip227Cell12, strip227Cell13]⟩,
    ⟨⟨(9662117481118913/35700000000000000), (13/48)⟩, [strip227Cell7, strip227Cell8, strip227Cell10, strip227Cell11, strip227Cell12, strip227Cell13]⟩,
    ⟨⟨(13/48), (230398451481853/850000000000000)⟩, [strip227Cell7, strip227Cell9, strip227Cell10, strip227Cell11, strip227Cell12, strip227Cell13]⟩,
    ⟨⟨(230398451481853/850000000000000), (19/70)⟩, [strip227Cell9, strip227Cell10, strip227Cell11, strip227Cell12, strip227Cell13]⟩]⟩

theorem strip227Box1_checked : strip227Box1.check 17 = true := by decide +kernel

def strip227Box2 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(16979/50000), (36453/25000)⟩, (87/500), (91107/100000), (47701/100000), (1483/2000), (87/500), (10253/100000), (11476963058524425070450961281486307564807442134019/8585046841614966344342948156881574428108750000000), ⟨(888165451/2000000000), (4560596411/10000000000)⟩, ⟨(15080161192529/100000000000000), (166247420970183/250000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell14, strip227Cell15]⟩]⟩

theorem strip227Box2_checked : strip227Box2.check 17 = true := by decide +kernel

def strip227Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip227Box0, strip227Box0_checked⟩,
   ⟨strip227Box1, strip227Box1_checked⟩,
   ⟨strip227Box2, strip227Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
