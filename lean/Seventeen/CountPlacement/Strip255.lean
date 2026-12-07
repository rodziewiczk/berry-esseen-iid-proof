module

public import Seventeen.Cover.Strip255

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip255Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/56), (32/105)⟩, ⟨(1/4), (1/2)⟩, strip255From0.certified 0 (by decide +kernel)⟩

def strip255Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 1 (by decide +kernel)⟩

def strip255Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 2 (by decide +kernel)⟩

def strip255Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/16)⟩, strip255From0.certified 3 (by decide +kernel)⟩

def strip255Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(17/56), (73/240)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 4 (by decide +kernel)⟩

def strip255Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(73/240), (32/105)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 5 (by decide +kernel)⟩

def strip255Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(17/56), (73/240)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 6 (by decide +kernel)⟩

def strip255Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(73/240), (32/105)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 7 (by decide +kernel)⟩

def strip255Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From0.certified 8 (by decide +kernel)⟩

def strip255Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From0.certified 9 (by decide +kernel)⟩

def strip255Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/2)⟩, strip255From0.certified 10 (by decide +kernel)⟩

def strip255Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 11 (by decide +kernel)⟩

def strip255Box0 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (2873/20000), (18421/20000), (41597/100000), (33197/50000), (2873/20000), (1239/12500), (8244582624502760193775521938967571616680982663497/6606921512860391603973913493439775876509375000000), ⟨(4597997567/10000000000), (1173488619/2500000000)⟩, ⟨(-23468598891381/31250000000000), (-43492458986253/125000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell0, strip255Cell1]⟩]⟩

theorem strip255Box0_checked : strip255Box0.check 17 = true := by decide +kernel

def strip255Box1 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-75673/100000), (443/1250)⟩, (1773/10000), (90237/100000), (21969/50000), (13643/20000), (1773/10000), (6101/50000), (223353832695415496471556138161348039131615905411543252630503/179317005958574240289925572941576470217595035910600000000000), ⟨(4597997567/10000000000), (188599681/400000000)⟩, ⟨(-14271903660313/40000000000000), (83549658683/500000000000)⟩⟩,
   [⟨⟨(17/56), (73/240)⟩, [strip255Cell2, strip255Cell3, strip255Cell4, strip255Cell6, strip255Cell8, strip255Cell9]⟩,
    ⟨⟨(73/240), (32/105)⟩, [strip255Cell2, strip255Cell3, strip255Cell5, strip255Cell7, strip255Cell8, strip255Cell9]⟩]⟩

theorem strip255Box1_checked : strip255Box1.check 17 = true := by decide +kernel

def strip255Box2 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(35439/100000), (123233/100000)⟩, (2243/20000), (46883/50000), (19113/50000), (63129/100000), (2243/20000), (7841/100000), (100149433391153379580887243996324560392433623203951/80118446147318163642574544784930471315512500000000), ⟨(4597997567/10000000000), (186967011/400000000)⟩, ⟨(162948435776913/1000000000000000), (23040505666563/40000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell10, strip255Cell11]⟩]⟩

theorem strip255Box2_checked : strip255Box2.check 17 = true := by decide +kernel

def strip255Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip255Box0, strip255Box0_checked⟩,
   ⟨strip255Box1, strip255Box1_checked⟩,
   ⟨strip255Box2, strip255Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
