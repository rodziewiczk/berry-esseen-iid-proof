module

public import Step15.Cover.Strip276

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(23/70), (1233898217950387/3750000000000000)⟩, ⟨(1/8), (5/32)⟩, strip276From0.certified 0 (by decide +kernel)⟩

def strip276Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(23/70), (79/240)⟩, ⟨(-27/32), (-13/16)⟩, strip276From0.certified 1 (by decide +kernel)⟩

def strip276Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(79/240), (277/840)⟩, ⟨(-27/32), (-13/16)⟩, strip276From0.certified 2 (by decide +kernel)⟩

def strip276Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(23/70), (277/840)⟩, ⟨(-13/16), (-3/4)⟩, strip276From0.certified 3 (by decide +kernel)⟩

def strip276Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(23/70), (277/840)⟩, ⟨(-3/4), (-1/2)⟩, strip276From0.certified 4 (by decide +kernel)⟩

def strip276Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 5 (by decide +kernel)⟩

def strip276Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/2), (-3/8)⟩, strip276From0.certified 6 (by decide +kernel)⟩

def strip276Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(23/70), (277/840)⟩, ⟨(-3/8), (-1/4)⟩, strip276From0.certified 7 (by decide +kernel)⟩

def strip276Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/4), 0⟩, strip276From0.certified 8 (by decide +kernel)⟩

def strip276Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(23/70), (277/840)⟩, ⟨0, (1/8)⟩, strip276From0.certified 9 (by decide +kernel)⟩

def strip276Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(821795804886923/2500000000000000), (277/840)⟩, ⟨(1/8), (3/16)⟩, strip276From0.certified 10 (by decide +kernel)⟩

def strip276Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(23/70), (277/840)⟩, ⟨0, (1/4)⟩, strip276From0.certified 11 (by decide +kernel)⟩

def strip276Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(23/70), (277/840)⟩, ⟨(1/4), (1/2)⟩, strip276From0.certified 12 (by decide +kernel)⟩

def strip276Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 13 (by decide +kernel)⟩

def strip276Box0 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-40357/25000), (-7727/10000)⟩, (18087/100000), (22043/25000), (23067/50000), (8703/12500), (18087/100000), (13729/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4827804791/10000000000)⟩, ⟨(-194835717950387/250000000000000), (-36293238202879/100000000000000)⟩⟩,
   [⟨⟨(23/70), (1233898217950387/3750000000000000)⟩, [strip276Cell0, strip276Cell1, strip276Cell3, strip276Cell4, strip276Cell5]⟩,
    ⟨⟨(1233898217950387/3750000000000000), (79/240)⟩, [strip276Cell1, strip276Cell3, strip276Cell4, strip276Cell5]⟩,
    ⟨⟨(79/240), (277/840)⟩, [strip276Cell2, strip276Cell3, strip276Cell4, strip276Cell5]⟩]⟩

theorem strip276Box0_checked : strip276Box0.check 15 = true := by decide +kernel

def strip276Box1 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (20683/100000), (21617/25000), (11981/25000), (4453/6250), (20683/100000), (15773/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4845695591/10000000000)⟩, ⟨(-374431744012161/1000000000000000), (97112585339231/500000000000000)⟩⟩,
   [⟨⟨(23/70), (821795804886923/2500000000000000)⟩, [strip276Cell6, strip276Cell7, strip276Cell8, strip276Cell9]⟩,
    ⟨⟨(821795804886923/2500000000000000), (277/840)⟩, [strip276Cell6, strip276Cell7, strip276Cell8, strip276Cell9, strip276Cell10]⟩]⟩

theorem strip276Box1_checked : strip276Box1.check 15 = true := by decide +kernel

def strip276Box2 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(40081/100000), (127037/100000)⟩, (12879/100000), (22897/25000), (8133/20000), (63569/100000), (12879/100000), (9839/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (9583423/20000000)⟩, ⟨(188257963039937/1000000000000000), (1217449307651/2000000000000)⟩⟩,
   [⟨⟨(23/70), (277/840)⟩, [strip276Cell11, strip276Cell12, strip276Cell13]⟩]⟩

theorem strip276Box2_checked : strip276Box2.check 15 = true := by decide +kernel

def strip276Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip276Box0, strip276Box0_checked⟩,
   ⟨strip276Box1, strip276Box1_checked⟩,
   ⟨strip276Box2, strip276Box2_checked⟩]

end Sharp.Step15.CountPlacement
