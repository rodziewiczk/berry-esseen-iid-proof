module

public import Step16.Cover.Strip251

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip251Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(251/840), (3/10)⟩, ⟨0, (1/8)⟩, strip251From0.certified 0 (by decide +kernel)⟩

def strip251Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(251/840), (503/1680)⟩, ⟨(1/8), (5/32)⟩, strip251From0.certified 1 (by decide +kernel)⟩

def strip251Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(251/840), (67/224)⟩, ⟨(5/32), (3/16)⟩, strip251From0.certified 2 (by decide +kernel)⟩

def strip251Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(67/224), (503/1680)⟩, ⟨(5/32), (3/16)⟩, strip251From0.certified 3 (by decide +kernel)⟩

def strip251Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 4 (by decide +kernel)⟩

def strip251Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(251/840), (503/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip251From0.certified 5 (by decide +kernel)⟩

def strip251Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(503/1680), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From0.certified 6 (by decide +kernel)⟩

def strip251Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From0.certified 7 (by decide +kernel)⟩

def strip251Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(251/840), (3/10)⟩, ⟨(-5/8), (-1/2)⟩, strip251From0.certified 8 (by decide +kernel)⟩

def strip251Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), (-3/8)⟩, strip251From0.certified 9 (by decide +kernel)⟩

def strip251Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/8), (-1/4)⟩, strip251From0.certified 10 (by decide +kernel)⟩

def strip251Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/4), 0⟩, strip251From0.certified 11 (by decide +kernel)⟩

def strip251Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 12 (by decide +kernel)⟩

def strip251Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/4)⟩, strip251From0.certified 13 (by decide +kernel)⟩

def strip251Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(251/840), (3/10)⟩, ⟨(1/4), (1/2)⟩, strip251From0.certified 14 (by decide +kernel)⟩

def strip251Box0 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (759/4000), (11129/12500), (9537/20000), (4579/6250), (759/4000), (3191/25000), (7417014290178099202231814274279639195016332692343209248708057/5912418852874310951947140511211706263795541346275150000000000), ⟨(4577361601/10000000000), (235509753/500000000)⟩, ⟨(-19438268483361/25000000000000), (-353788855502891/1000000000000000)⟩⟩,
   [⟨⟨(251/840), (67/224)⟩, [strip251Cell0, strip251Cell1, strip251Cell2, strip251Cell5, strip251Cell7]⟩,
    ⟨⟨(67/224), (503/1680)⟩, [strip251Cell0, strip251Cell1, strip251Cell3, strip251Cell5, strip251Cell7]⟩,
    ⟨⟨(503/1680), (3/10)⟩, [strip251Cell0, strip251Cell4, strip251Cell6, strip251Cell7]⟩]⟩

theorem strip251Box0_checked : strip251Box0.check 16 = true := by decide +kernel

def strip251Box1 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-19323/25000), (36093/100000)⟩, (11263/50000), (86783/100000), (25271/50000), (18841/25000), (11263/50000), (15399/100000), (403347941801869290912540816562778788370178030754042111024443/322130393916273464527545682006301941061180922239350000000000), ⟨(4577361601/10000000000), (4733695703/10000000000)⟩, ⟨(-91469202069069/250000000000000), (170853279008379/1000000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell8, strip251Cell9, strip251Cell10, strip251Cell11]⟩]⟩

theorem strip251Box1_checked : strip251Box1.check 16 = true := by decide +kernel

def strip251Box2 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(9023/25000), (17913/12500)⟩, (8167/50000), (90597/100000), (22507/50000), (70239/100000), (8167/50000), (5477/50000), (2088882960138523969696189350924874764906251678547/1661983795780218573215602789851970250648000000000), ⟨(4577361601/10000000000), (938528103/2000000000)⟩, ⟨(41301533725823/250000000000000), (16811853909039/25000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell12, strip251Cell13, strip251Cell14]⟩]⟩

theorem strip251Box2_checked : strip251Box2.check 16 = true := by decide +kernel

def strip251Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip251Box0, strip251Box0_checked⟩,
   ⟨strip251Box1, strip251Box1_checked⟩,
   ⟨strip251Box2, strip251Box2_checked⟩]

end Sharp.Step16.CountPlacement
