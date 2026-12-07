module

public import Seventeen.Cover.Strip247

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip247Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(247/840), (5011345380959997/17000000000000000)⟩, ⟨0, (1/4)⟩, strip247From0.certified 0 (by decide +kernel)⟩

def strip247Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(247/840), (31/105)⟩, ⟨(1/4), (1/2)⟩, strip247From0.certified 1 (by decide +kernel)⟩

def strip247Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 2 (by decide +kernel)⟩

def strip247Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 3 (by decide +kernel)⟩

def strip247Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/4)⟩, strip247From0.certified 4 (by decide +kernel)⟩

def strip247Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/2)⟩, strip247From0.certified 5 (by decide +kernel)⟩

def strip247Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 6 (by decide +kernel)⟩

def strip247Box0 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-163259/100000), (-76129/100000)⟩, (999/6250), (91409/100000), (10993/25000), (69333/100000), (999/6250), (2107/20000), (65096532605770397465427440126321805429194495958683/51222356665026525664475292330898115686146250000000), ⟨(455613451/1000000000), (4663420583/10000000000)⟩, ⟨(-761345380959997/1000000000000000), (-34685396411179/100000000000000)⟩⟩,
   [⟨⟨(247/840), (5011345380959997/17000000000000000)⟩, [strip247Cell0, strip247Cell1, strip247Cell2]⟩,
    ⟨⟨(5011345380959997/17000000000000000), (31/105)⟩, [strip247Cell1, strip247Cell2]⟩]⟩

theorem strip247Box0_checked : strip247Box0.check 17 = true := by decide +kernel

def strip247Box1 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-7613/10000), (7027/20000)⟩, (19153/100000), (89641/100000), (11547/25000), (70869/100000), (19153/100000), (12697/100000), (590799065068763050421336001851599254052801994263280007153783/465746813624636144361274167037144620112543121797583750000000), ⟨(455613451/1000000000), (292710283/625000000)⟩, ⟨(-2228403384479/6250000000000), (2056875158641/12500000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell3, strip247Cell4]⟩]⟩

theorem strip247Box1_checked : strip247Box1.check 17 = true := by decide +kernel

def strip247Box2 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(17567/50000), (64437/50000)⟩, (1531/12500), (93357/100000), (40009/100000), (65519/100000), (1531/12500), (8173/100000), (261078568381952306031268722040743817355733385477/204831011713308237566368866383008238433750000000), ⟨(455613451/1000000000), (927959629/2000000000)⟩, ⟨(8003761493717/50000000000000), (59794934613873/100000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell5, strip247Cell6]⟩]⟩

theorem strip247Box2_checked : strip247Box2.check 17 = true := by decide +kernel

def strip247Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip247Box0, strip247Box0_checked⟩,
   ⟨strip247Box1, strip247Box1_checked⟩,
   ⟨strip247Box2, strip247Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
