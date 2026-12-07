module

public import Step15.Cover.Strip373

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip373Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(373/840), (187/420)⟩, ⟨0, (1/2)⟩, strip373From0.certified 0 (by decide +kernel)⟩

def strip373Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(373/840), (187/420)⟩, ⟨(-1/2), 0⟩, strip373From0.certified 1 (by decide +kernel)⟩

def strip373Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(373/840), (187/420)⟩, ⟨(-1/2), 0⟩, strip373From0.certified 2 (by decide +kernel)⟩

def strip373Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(373/840), (187/420)⟩, ⟨0, (1/2)⟩, strip373From0.certified 3 (by decide +kernel)⟩

def strip373Box0 : CountCover :=
  ⟨⟨⟨(373/840), (187/420)⟩, ⟨(-91507/100000), (21347/50000)⟩, (1009/25000), (48481/50000), (791/2500), (38003/100000), (3707/100000), (1009/25000), (4276105263763/4200000000000), ⟨(4968594681/10000000000), (999383411/2000000000)⟩, ⟨(-91450577790377/200000000000000), (21333837674617/100000000000000)⟩⟩,
   [⟨⟨(373/840), (187/420)⟩, [strip373Cell0, strip373Cell1]⟩]⟩

theorem strip373Box0_checked : strip373Box0.check 15 = true := by decide +kernel

def strip373Box1 : CountCover :=
  ⟨⟨⟨(373/840), (187/420)⟩, ⟨(42693/100000), (3469/5000)⟩, (503/25000), (98461/100000), (7519/25000), (17881/50000), (1863/100000), (503/25000), (4276105263763/4200000000000), ⟨(4968594681/10000000000), (2491698553/5000000000)⟩, ⟨(212124212715933/1000000000000000), (8643702280357/25000000000000)⟩⟩,
   [⟨⟨(373/840), (187/420)⟩, [strip373Cell2, strip373Cell3]⟩]⟩

theorem strip373Box1_checked : strip373Box1.check 15 = true := by decide +kernel

def strip373Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip373Box0, strip373Box0_checked⟩,
   ⟨strip373Box1, strip373Box1_checked⟩]

end Sharp.Step15.CountPlacement
