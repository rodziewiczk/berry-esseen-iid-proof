module

public import Seventeen.Cover.Strip269

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip269Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 0 (by decide +kernel)⟩

def strip269Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(269/840), (9/28)⟩, ⟨0, (1/4)⟩, strip269From0.certified 1 (by decide +kernel)⟩

def strip269Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(269/840), (9/28)⟩, ⟨0, (1/8)⟩, strip269From0.certified 2 (by decide +kernel)⟩

def strip269Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(269/840), (77/240)⟩, ⟨(1/8), (5/32)⟩, strip269From0.certified 3 (by decide +kernel)⟩

def strip269Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(269/840), (359/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip269From0.certified 4 (by decide +kernel)⟩

def strip269Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(359/1120), (77/240)⟩, ⟨(-27/32), (-13/16)⟩, strip269From0.certified 5 (by decide +kernel)⟩

def strip269Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(77/240), (9/28)⟩, ⟨(1/8), (5/32)⟩, strip269From0.certified 6 (by decide +kernel)⟩

def strip269Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(77/240), (1079/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip269From0.certified 7 (by decide +kernel)⟩

def strip269Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(1079/3360), (9/28)⟩, ⟨(-27/32), (-13/16)⟩, strip269From0.certified 8 (by decide +kernel)⟩

def strip269Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(269/840), (9/28)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 9 (by decide +kernel)⟩

def strip269Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(269/840), (9/28)⟩, ⟨(-3/4), (-1/2)⟩, strip269From0.certified 10 (by decide +kernel)⟩

def strip269Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 11 (by decide +kernel)⟩

def strip269Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 12 (by decide +kernel)⟩

def strip269Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(269/840), (9/28)⟩, ⟨0, (1/2)⟩, strip269From0.certified 13 (by decide +kernel)⟩

def strip269Box0 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-155143/100000), (-18817/25000)⟩, (3267/25000), (18509/20000), (7863/20000), (1957/3125), (3267/25000), (97/1000), (338005847899/280000000000), ⟨(116641989/250000000), (2375917211/5000000000)⟩, ⟨(-368606923866173/500000000000000), (-2194852307013/6250000000000)⟩⟩,
   [⟨⟨(269/840), (9/28)⟩, [strip269Cell0, strip269Cell1]⟩]⟩

theorem strip269Box0_checked : strip269Box0.check 17 = true := by decide +kernel

def strip269Box1 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-75269/100000), (35709/100000)⟩, (16013/100000), (727/800), (41273/100000), (32209/50000), (16013/100000), (11817/100000), (338005847899/280000000000), ⟨(116641989/250000000), (596253481/1250000000)⟩, ⟨(-44879403261389/125000000000000), (21291615553029/125000000000000)⟩⟩,
   [⟨⟨(269/840), (359/1120)⟩, [strip269Cell2, strip269Cell3, strip269Cell4, strip269Cell9, strip269Cell10, strip269Cell11]⟩,
    ⟨⟨(359/1120), (77/240)⟩, [strip269Cell2, strip269Cell3, strip269Cell5, strip269Cell9, strip269Cell10, strip269Cell11]⟩,
    ⟨⟨(77/240), (1079/3360)⟩, [strip269Cell2, strip269Cell6, strip269Cell7, strip269Cell9, strip269Cell10, strip269Cell11]⟩,
    ⟨⟨(1079/3360), (9/28)⟩, [strip269Cell2, strip269Cell6, strip269Cell8, strip269Cell9, strip269Cell10, strip269Cell11]⟩]⟩

theorem strip269Box1_checked : strip269Box1.check 17 = true := by decide +kernel

def strip269Box2 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(8927/25000), (3177/2500)⟩, (1531/12500), (46579/50000), (39849/100000), (31493/50000), (1531/12500), (907/10000), (338005847899/280000000000), ⟨(116641989/250000000), (474675627/1000000000)⟩, ⟨(1041263035803/6250000000000), (1508044466979/2500000000000)⟩⟩,
   [⟨⟨(269/840), (9/28)⟩, [strip269Cell12, strip269Cell13]⟩]⟩

theorem strip269Box2_checked : strip269Box2.check 17 = true := by decide +kernel

def strip269Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip269Box0, strip269Box0_checked⟩,
   ⟨strip269Box1, strip269Box1_checked⟩,
   ⟨strip269Box2, strip269Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
