module

public import Step16.Cover.Strip264

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip264Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/35), (53/168)⟩, ⟨(-3/4), (-1/2)⟩, strip264From0.certified 0 (by decide +kernel)⟩

def strip264Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 1 (by decide +kernel)⟩

def strip264Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/2), (-1/4)⟩, strip264From0.certified 2 (by decide +kernel)⟩

def strip264Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/4), 0⟩, strip264From0.certified 3 (by decide +kernel)⟩

def strip264Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/35), (53/168)⟩, ⟨0, (1/8)⟩, strip264From0.certified 4 (by decide +kernel)⟩

def strip264Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(11/35), (529/1680)⟩, ⟨(1/8), (3/16)⟩, strip264From0.certified 5 (by decide +kernel)⟩

def strip264Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(529/1680), (53/168)⟩, ⟨(1/8), (3/16)⟩, strip264From0.certified 6 (by decide +kernel)⟩

def strip264Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(11/35), (53/168)⟩, ⟨(-13/16), (-3/4)⟩, strip264From0.certified 7 (by decide +kernel)⟩

def strip264Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/35), (53/168)⟩, ⟨0, (1/2)⟩, strip264From0.certified 8 (by decide +kernel)⟩

def strip264Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 9 (by decide +kernel)⟩

def strip264Box0 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (526/3125), (44997/50000), (44377/100000), (6851/10000), (526/3125), (12049/100000), (207596743833035203798201561863888380227204317174073875682987/170194848006060237390424133317145212630042701477670000000000), ⟨(4642307659/10000000000), (95177931/200000000)⟩, ⟨(-1542168015993/2000000000000), (-17821819102901/50000000000000)⟩⟩,
   [⟨⟨(11/35), (53/168)⟩, [strip264Cell0, strip264Cell1]⟩]⟩

theorem strip264Box0_checked : strip264Box0.check 16 = true := by decide +kernel

def strip264Box1 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-76781/100000), (36433/100000)⟩, (2463/12500), (44091/50000), (4641/10000), (17567/25000), (2463/12500), (1783/12500), (2490175051785564931888847020026578767827080055151923636659/2042738981347560121309171135609605255730234184780625000000), ⟨(4642307659/10000000000), (2388859371/5000000000)⟩, ⟨(-183419011364751/500000000000000), (87033313463643/500000000000000)⟩⟩,
   [⟨⟨(11/35), (529/1680)⟩, [strip264Cell2, strip264Cell3, strip264Cell4, strip264Cell5, strip264Cell7]⟩,
    ⟨⟨(529/1680), (53/168)⟩, [strip264Cell2, strip264Cell3, strip264Cell4, strip264Cell6, strip264Cell7]⟩]⟩

theorem strip264Box1_checked : strip264Box1.check 16 = true := by decide +kernel

def strip264Box2 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(2277/6250), (1579/1250)⟩, (2501/20000), (46259/50000), (39851/100000), (63859/100000), (2501/20000), (9057/100000), (684595073521/560000000000), ⟨(4642307659/10000000000), (295649833/625000000)⟩, ⟨(10570534539543/62500000000000), (466831086307/781250000000)⟩⟩,
   [⟨⟨(11/35), (53/168)⟩, [strip264Cell8, strip264Cell9]⟩]⟩

theorem strip264Box2_checked : strip264Box2.check 16 = true := by decide +kernel

def strip264Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip264Box0, strip264Box0_checked⟩,
   ⟨strip264Box1, strip264Box1_checked⟩,
   ⟨strip264Box2, strip264Box2_checked⟩]

end Sharp.Step16.CountPlacement
