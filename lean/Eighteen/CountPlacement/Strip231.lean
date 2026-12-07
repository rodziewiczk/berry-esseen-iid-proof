module

public import Eighteen.Cover.Strip231

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip231Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/4)⟩, strip231From0.certified 0 (by decide +kernel)⟩

def strip231Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/40), (29/105)⟩, ⟨(1/4), (1/2)⟩, strip231From0.certified 1 (by decide +kernel)⟩

def strip231Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 2 (by decide +kernel)⟩

def strip231Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-3/8)⟩, strip231From0.certified 3 (by decide +kernel)⟩

def strip231Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/40), (463/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip231From0.certified 4 (by decide +kernel)⟩

def strip231Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(463/1680), (29/105)⟩, ⟨(-3/8), (-5/16)⟩, strip231From0.certified 5 (by decide +kernel)⟩

def strip231Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/40), (29/105)⟩, ⟨(-5/16), (-1/4)⟩, strip231From0.certified 6 (by decide +kernel)⟩

def strip231Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 7 (by decide +kernel)⟩

def strip231Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/40), (29/105)⟩, ⟨0, (1/8)⟩, strip231From0.certified 8 (by decide +kernel)⟩

def strip231Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(11/40), (29/105)⟩, ⟨0, (1/2)⟩, strip231From0.certified 9 (by decide +kernel)⟩

def strip231Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 10 (by decide +kernel)⟩

def strip231Box0 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-166273/100000), (-15291/20000)⟩, (14177/100000), (46529/50000), (10769/25000), (13919/20000), (14177/100000), (2159/25000), (798934500843126824816522622836250427324119396718177/601180538524223393834683244748635469107081250000000), ⟨(2232571387/5000000000), (182333939/400000000)⟩, ⟨(-30317211039347/40000000000000), (-34138249078617/100000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell0, strip231Cell1, strip231Cell2]⟩]⟩

theorem strip231Box0_checked : strip231Box0.check 18 = true := by decide +kernel

def strip231Box1 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-9557/12500), (31997/100000)⟩, (24279/100000), (5501/6250), (51507/100000), (19039/25000), (24279/100000), (7289/50000), (2326353602418040829774470390150300460868991479496024757677321/1771622551559999303948933746956558512848209310418775000000000), ⟨(2232571387/5000000000), (2309749069/5000000000)⟩, ⟨(-22074271852433/62500000000000), (73905040960793/500000000000000)⟩⟩,
   [⟨⟨(11/40), (463/1680)⟩, [strip231Cell3, strip231Cell4, strip231Cell6, strip231Cell7, strip231Cell8]⟩,
    ⟨⟨(463/1680), (29/105)⟩, [strip231Cell3, strip231Cell5, strip231Cell6, strip231Cell7, strip231Cell8]⟩]⟩

theorem strip231Box1_checked : strip231Box1.check 18 = true := by decide +kernel

def strip231Box2 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(7999/25000), (130779/100000)⟩, (579/5000), (94279/100000), (1257/3125), (6683/10000), (579/5000), (7123/100000), (179270301074564029107533072100114680313487525665227/134552905462925777625090556965988234356300000000000), ⟨(2232571387/5000000000), (1135623811/2500000000)⟩, ⟨(17858338524613/125000000000000), (148515746378769/250000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell9, strip231Cell10]⟩]⟩

theorem strip231Box2_checked : strip231Box2.check 18 = true := by decide +kernel

def strip231Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip231Box0, strip231Box0_checked⟩,
   ⟨strip231Box1, strip231Box1_checked⟩,
   ⟨strip231Box2, strip231Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
