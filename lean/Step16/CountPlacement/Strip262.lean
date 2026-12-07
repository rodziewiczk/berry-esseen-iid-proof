module

public import Step16.Cover.Strip262

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip262Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(131/420), (263/840)⟩, ⟨(-13/16), (-3/4)⟩, strip262From0.certified 0 (by decide +kernel)⟩

def strip262Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From0.certified 1 (by decide +kernel)⟩

def strip262Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 2 (by decide +kernel)⟩

def strip262Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), (-1/4)⟩, strip262From0.certified 3 (by decide +kernel)⟩

def strip262Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/4), 0⟩, strip262From0.certified 4 (by decide +kernel)⟩

def strip262Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(131/420), (263/840)⟩, ⟨0, (1/8)⟩, strip262From0.certified 5 (by decide +kernel)⟩

def strip262Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(131/420), (263/840)⟩, ⟨(1/8), (3/16)⟩, strip262From0.certified 6 (by decide +kernel)⟩

def strip262Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(131/420), (263/840)⟩, ⟨0, (1/4)⟩, strip262From0.certified 7 (by decide +kernel)⟩

def strip262Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(131/420), (263/840)⟩, ⟨(1/4), (1/2)⟩, strip262From0.certified 8 (by decide +kernel)⟩

def strip262Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 9 (by decide +kernel)⟩

def strip262Box0 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (3397/20000), (89953/100000), (559/1250), (1727/2500), (3397/20000), (6017/50000), (7013278304931437381717962049723007171618916618912401674200291/5725305427528457897231630512366837775477899371526140000000000), ⟨(1158177937/2500000000), (1187650609/2500000000)⟩, ⟨(-19243502817627/25000000000000), (-4446245100143/12500000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell0, strip262Cell1, strip262Cell2]⟩]⟩

theorem strip262Box0_checked : strip262Box0.check 16 = true := by decide +kernel

def strip262Box1 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-76781/100000), (36433/100000)⟩, (20273/100000), (43947/50000), (377/800), (71071/100000), (20273/100000), (14477/100000), (8834356443810048565807863213658067215671916948349277603097/7221579646553771907596448033235916020833494952630000000000), ⟨(1158177937/2500000000), (2386091129/5000000000)⟩, ⟨(-183206462975749/500000000000000), (86932458102857/500000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell3, strip262Cell4, strip262Cell5, strip262Cell6]⟩]⟩

theorem strip262Box1_checked : strip262Box1.check 16 = true := by decide +kernel

def strip262Box2 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(2277/6250), (128251/100000)⟩, (807/6250), (92321/100000), (10113/25000), (32343/50000), (807/6250), (4629/50000), (11815645165484683137556727979890886627693714593286163/9622071507213248217414563257322884445412520000000000), ⟨(1158177937/2500000000), (4723733799/10000000000)⟩, ⟨(2637171162549/15625000000000), (605823583455549/1000000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell7, strip262Cell8, strip262Cell9]⟩]⟩

theorem strip262Box2_checked : strip262Box2.check 16 = true := by decide +kernel

def strip262Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip262Box0, strip262Box0_checked⟩,
   ⟨strip262Box1, strip262Box1_checked⟩,
   ⟨strip262Box2, strip262Box2_checked⟩]

end Sharp.Step16.CountPlacement
