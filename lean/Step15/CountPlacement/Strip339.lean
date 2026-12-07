module

public import Step15.Cover.Strip339

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip339Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(113/280), (97/240)⟩, ⟨(1/8), (3/16)⟩, strip339From0.certified 0 (by decide +kernel)⟩

def strip339Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(97/240), (17/42)⟩, ⟨(1/8), (3/16)⟩, strip339From0.certified 1 (by decide +kernel)⟩

def strip339Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(113/280), (17/42)⟩, ⟨(-13/16), (-3/4)⟩, strip339From0.certified 2 (by decide +kernel)⟩

def strip339Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(113/280), (17/42)⟩, ⟨(-3/4), (-1/2)⟩, strip339From0.certified 3 (by decide +kernel)⟩

def strip339Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(113/280), (17/42)⟩, ⟨(-1/2), (-1/4)⟩, strip339From0.certified 4 (by decide +kernel)⟩

def strip339Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(113/280), (17/42)⟩, ⟨(-1/4), 0⟩, strip339From0.certified 5 (by decide +kernel)⟩

def strip339Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(113/280), (17/42)⟩, ⟨0, (1/8)⟩, strip339From0.certified 6 (by decide +kernel)⟩

def strip339Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(113/280), (97/240)⟩, ⟨(1/8), (5/32)⟩, strip339From0.certified 7 (by decide +kernel)⟩

def strip339Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(113/280), (97/240)⟩, ⟨(5/32), (3/16)⟩, strip339From0.certified 8 (by decide +kernel)⟩

def strip339Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(97/240), (17/42)⟩, ⟨(1/8), (5/32)⟩, strip339From0.certified 9 (by decide +kernel)⟩

def strip339Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(97/240), (17/42)⟩, ⟨(5/32), (3/16)⟩, strip339From0.certified 10 (by decide +kernel)⟩

def strip339Cell11 : CountRectangle :=
  ⟨11, 7, ⟨(113/280), (17/42)⟩, ⟨(-13/16), (-3/4)⟩, strip339From0.certified 11 (by decide +kernel)⟩

def strip339Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(113/280), (17/42)⟩, ⟨(1/4), (1/2)⟩, strip339From0.certified 12 (by decide +kernel)⟩

def strip339Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(113/280), (17/42)⟩, ⟨0, (1/2)⟩, strip339From0.certified 13 (by decide +kernel)⟩

def strip339Box0 : CountCover :=
  ⟨⟨⟨(113/280), (17/42)⟩, ⟨(-9027/5000), (40899/100000)⟩, (15069/100000), (4463/5000), (45591/100000), (15377/25000), (14931/100000), (15069/100000), (221677561271/210000000000), ⟨(4906134227/10000000000), (5009747551/10000000000)⟩, ⟨(-45222991142877/50000000000000), (204893665088349/1000000000000000)⟩⟩,
   [⟨⟨(113/280), (97/240)⟩, [strip339Cell0, strip339Cell2, strip339Cell3, strip339Cell4, strip339Cell5, strip339Cell6, strip339Cell7, strip339Cell8, strip339Cell11, strip339Cell12]⟩,
    ⟨⟨(97/240), (17/42)⟩, [strip339Cell1, strip339Cell2, strip339Cell3, strip339Cell4, strip339Cell5, strip339Cell6, strip339Cell9, strip339Cell10, strip339Cell11, strip339Cell12]⟩]⟩

theorem strip339Box0_checked : strip339Box0.check 15 = true := by decide +kernel

def strip339Box1 : CountCover :=
  ⟨⟨⟨(113/280), (17/42)⟩, ⟨(20449/50000), (86051/100000)⟩, (4651/100000), (96411/100000), (31547/100000), (8917/20000), (929/20000), (4651/100000), (221677561271/210000000000), ⟨(4906134227/10000000000), (987988607/2000000000)⟩, ⟨(100325538807923/500000000000000), (85017407620957/200000000000000)⟩⟩,
   [⟨⟨(113/280), (17/42)⟩, [strip339Cell13]⟩]⟩

theorem strip339Box1_checked : strip339Box1.check 15 = true := by decide +kernel

def strip339Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip339Box0, strip339Box0_checked⟩,
   ⟨strip339Box1, strip339Box1_checked⟩]

end Sharp.Step15.CountPlacement
