module

public import Eighteen.Cover.Strip238

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(17/60), (2554285090487191/9000000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip238From0.certified 0 (by decide +kernel)⟩

def strip238Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-5/8)⟩, strip238From0.certified 1 (by decide +kernel)⟩

def strip238Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(17/60), (239/840)⟩, ⟨(-5/8), (-1/2)⟩, strip238From0.certified 2 (by decide +kernel)⟩

def strip238Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), (-3/8)⟩, strip238From0.certified 3 (by decide +kernel)⟩

def strip238Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/8), (-5/16)⟩, strip238From0.certified 4 (by decide +kernel)⟩

def strip238Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(17/60), (239/840)⟩, ⟨(-5/16), (-1/4)⟩, strip238From0.certified 5 (by decide +kernel)⟩

def strip238Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From0.certified 6 (by decide +kernel)⟩

def strip238Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 7 (by decide +kernel)⟩

def strip238Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(17/60), (239/840)⟩, ⟨0, (1/4)⟩, strip238From0.certified 8 (by decide +kernel)⟩

def strip238Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(510121223678837/1800000000000000), (239/840)⟩, ⟨(1/4), (1/2)⟩, strip238From0.certified 9 (by decide +kernel)⟩

def strip238Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(17/60), (239/840)⟩, ⟨0, (1/2)⟩, strip238From0.certified 10 (by decide +kernel)⟩

def strip238Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 11 (by decide +kernel)⟩

def strip238Box0 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-184441/100000), (-15221/20000)⟩, (11807/50000), (8821/10000), (50807/100000), (38331/50000), (11807/50000), (14649/100000), (18883033109838557382077937046272182320191518003102574925285213/14635752436174349163587432844432914109595146458648900000000000), ⟨(4506168611/10000000000), (2327492751/5000000000)⟩, ⟨(-429285090487191/500000000000000), (-68588392428031/200000000000000)⟩⟩,
   [⟨⟨(17/60), (2554285090487191/9000000000000000)⟩, [strip238Cell0, strip238Cell1, strip238Cell2, strip238Cell3, strip238Cell4, strip238Cell5, strip238Cell6]⟩,
    ⟨⟨(2554285090487191/9000000000000000), (239/840)⟩, [strip238Cell1, strip238Cell2, strip238Cell3, strip238Cell4, strip238Cell5, strip238Cell6]⟩]⟩

theorem strip238Box0_checked : strip238Box0.check 18 = true := by decide +kernel

def strip238Box1 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-38053/50000), (32231/100000)⟩, (17157/100000), (91437/100000), (44179/100000), (13839/20000), (17157/100000), (5409/50000), (70764118578717942467216577708000716859426304270408610100357631/54406969805020832875199263958858990963325222860272800000000000), ⟨(4506168611/10000000000), (461629373/1000000000)⟩, ⟨(-17566382530769/50000000000000), (14878776321163/100000000000000)⟩⟩,
   [⟨⟨(17/60), (510121223678837/1800000000000000)⟩, [strip238Cell7, strip238Cell8]⟩,
    ⟨⟨(510121223678837/1800000000000000), (239/840)⟩, [strip238Cell7, strip238Cell8, strip238Cell9]⟩]⟩

theorem strip238Box1_checked : strip238Box1.check 18 = true := by decide +kernel

def strip238Box2 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(3223/10000), (133661/100000)⟩, (12481/100000), (46907/50000), (20601/50000), (66949/100000), (12481/100000), (317/4000), (24482732826113614080829312552649696104806744626351249/18766119160403437059071550316519004813215200000000000), ⟨(4506168611/10000000000), (4588070403/10000000000)⟩, ⟨(14523381433253/100000000000000), (613246078135383/1000000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell10, strip238Cell11]⟩]⟩

theorem strip238Box2_checked : strip238Box2.check 18 = true := by decide +kernel

def strip238Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip238Box0, strip238Box0_checked⟩,
   ⟨strip238Box1, strip238Box1_checked⟩,
   ⟨strip238Box2, strip238Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
