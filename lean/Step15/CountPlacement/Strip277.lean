module

public import Step15.Cover.Strip277

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip277Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(277/840), (19812350452819/60000000000000)⟩, ⟨(1/8), (3/16)⟩, strip277From0.certified 0 (by decide +kernel)⟩

def strip277Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(277/840), (139/420)⟩, ⟨(-13/16), (-3/4)⟩, strip277From0.certified 1 (by decide +kernel)⟩

def strip277Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(277/840), (139/420)⟩, ⟨(-3/4), (-1/2)⟩, strip277From0.certified 2 (by decide +kernel)⟩

def strip277Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 3 (by decide +kernel)⟩

def strip277Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), (-1/4)⟩, strip277From0.certified 4 (by decide +kernel)⟩

def strip277Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/4), 0⟩, strip277From0.certified 5 (by decide +kernel)⟩

def strip277Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/8)⟩, strip277From0.certified 6 (by decide +kernel)⟩

def strip277Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(277/840), (37/112)⟩, ⟨(1/8), (3/16)⟩, strip277From0.certified 7 (by decide +kernel)⟩

def strip277Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(37/112), (139/420)⟩, ⟨(1/8), (3/16)⟩, strip277From0.certified 8 (by decide +kernel)⟩

def strip277Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/4)⟩, strip277From0.certified 9 (by decide +kernel)⟩

def strip277Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(277/840), (139/420)⟩, ⟨(1/4), (1/2)⟩, strip277From0.certified 10 (by decide +kernel)⟩

def strip277Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 11 (by decide +kernel)⟩

def strip277Box0 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-158629/100000), (-7727/10000)⟩, (863/5000), (17741/20000), (45239/100000), (17111/25000), (863/5000), (13151/100000), (20720593169/17500000000), ⟨(470126569/1000000000), (19305111/40000000)⟩, ⟨(-3062350452819/4000000000000), (-3632667998663/10000000000000)⟩⟩,
   [⟨⟨(277/840), (19812350452819/60000000000000)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3]⟩,
    ⟨⟨(19812350452819/60000000000000), (139/420)⟩, [strip277Cell1, strip277Cell2, strip277Cell3]⟩]⟩

theorem strip277Box0_checked : strip277Box0.check 15 = true := by decide +kernel

def strip277Box1 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-77271/100000), (20041/50000)⟩, (1267/6250), (43357/50000), (11857/25000), (70591/100000), (1267/6250), (15503/100000), (20720593169/17500000000), ⟨(470126569/1000000000), (484703589/1000000000)⟩, ⟨(-37453531025619/100000000000000), (9713944627149/50000000000000)⟩⟩,
   [⟨⟨(277/840), (37/112)⟩, [strip277Cell4, strip277Cell5, strip277Cell6, strip277Cell7]⟩,
    ⟨⟨(37/112), (139/420)⟩, [strip277Cell4, strip277Cell5, strip277Cell6, strip277Cell8]⟩]⟩

theorem strip277Box1_checked : strip277Box1.check 15 = true := by decide +kernel

def strip277Box2 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(40081/100000), (15733/12500)⟩, (6303/50000), (91741/100000), (20163/50000), (15769/25000), (6303/50000), (1211/12500), (20720593169/17500000000), ⟨(470126569/1000000000), (2397013259/5000000000)⟩, ⟨(18843143012089/100000000000000), (37712209603847/62500000000000)⟩⟩,
   [⟨⟨(277/840), (139/420)⟩, [strip277Cell9, strip277Cell10, strip277Cell11]⟩]⟩

theorem strip277Box2_checked : strip277Box2.check 15 = true := by decide +kernel

def strip277Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip277Box0, strip277Box0_checked⟩,
   ⟨strip277Box1, strip277Box1_checked⟩,
   ⟨strip277Box2, strip277Box2_checked⟩]

end Sharp.Step15.CountPlacement
