module

public import Step15.Cover.Strip279

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip279Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(93/280), (1/3)⟩, ⟨(-13/16), (-3/4)⟩, strip279From0.certified 0 (by decide +kernel)⟩

def strip279Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(93/280), (1/3)⟩, ⟨(-3/4), (-1/2)⟩, strip279From0.certified 1 (by decide +kernel)⟩

def strip279Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 2 (by decide +kernel)⟩

def strip279Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), (-1/4)⟩, strip279From0.certified 3 (by decide +kernel)⟩

def strip279Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/4), 0⟩, strip279From0.certified 4 (by decide +kernel)⟩

def strip279Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/16)⟩, strip279From0.certified 5 (by decide +kernel)⟩

def strip279Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(93/280), (559/1680)⟩, ⟨(1/16), (1/8)⟩, strip279From0.certified 6 (by decide +kernel)⟩

def strip279Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(559/1680), (1/3)⟩, ⟨(1/16), (1/8)⟩, strip279From0.certified 7 (by decide +kernel)⟩

def strip279Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(93/280), (559/1680)⟩, ⟨(1/8), (3/16)⟩, strip279From0.certified 8 (by decide +kernel)⟩

def strip279Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(559/1680), (1/3)⟩, ⟨(1/8), (3/16)⟩, strip279From0.certified 9 (by decide +kernel)⟩

def strip279Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(832167934105273/2500000000000000), (1/3)⟩, ⟨(-13/16), (-3/4)⟩, strip279From0.certified 10 (by decide +kernel)⟩

def strip279Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/2)⟩, strip279From0.certified 11 (by decide +kernel)⟩

def strip279Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 12 (by decide +kernel)⟩

def strip279Box0 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (8309/50000), (17817/20000), (11103/25000), (67347/100000), (8309/50000), (12783/100000), (11785113019/10000000000), ⟨(294363707/625000000), (75470673/156250000)⟩, ⟨(-5953805922297/7812500000000), (-2274548363989/6250000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell0, strip279Cell1, strip279Cell2]⟩]⟩

theorem strip279Box0_checked : strip279Box0.check 15 = true := by decide +kernel

def strip279Box1 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-77271/100000), (20041/50000)⟩, (2481/12500), (4347/5000), (46809/100000), (34907/50000), (2481/12500), (611/4000), (11785113019/10000000000), ⟨(294363707/625000000), (4852362541/10000000000)⟩, ⟨(-374946905905611/1000000000000000), (97246197684181/500000000000000)⟩⟩,
   [⟨⟨(93/280), (559/1680)⟩, [strip279Cell3, strip279Cell4, strip279Cell5, strip279Cell6, strip279Cell8]⟩,
    ⟨⟨(559/1680), (832167934105273/2500000000000000)⟩, [strip279Cell3, strip279Cell4, strip279Cell5, strip279Cell7, strip279Cell9]⟩,
    ⟨⟨(832167934105273/2500000000000000), (1/3)⟩, [strip279Cell3, strip279Cell4, strip279Cell5, strip279Cell7, strip279Cell9, strip279Cell10]⟩]⟩

theorem strip279Box1_checked : strip279Box1.check 15 = true := by decide +kernel

def strip279Box2 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(40081/100000), (123651/100000)⟩, (12099/100000), (3681/4000), (39689/100000), (7771/12500), (12099/100000), (2349/25000), (11785113019/10000000000), ⟨(294363707/625000000), (4798835507/10000000000)⟩, ⟨(11798391740267/62500000000000), (593380809276057/1000000000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell11, strip279Cell12]⟩]⟩

theorem strip279Box2_checked : strip279Box2.check 15 = true := by decide +kernel

def strip279Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip279Box0, strip279Box0_checked⟩,
   ⟨strip279Box1, strip279Box1_checked⟩,
   ⟨strip279Box2, strip279Box2_checked⟩]

end Sharp.Step15.CountPlacement
