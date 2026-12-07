module

public import Step16.Cover.Strip373

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip373Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(373/840), (187/420)⟩, ⟨(-1/2), 0⟩, strip373From0.certified 0 (by decide +kernel)⟩

def strip373Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(373/840), (187/420)⟩, ⟨0, (1/2)⟩, strip373From0.certified 1 (by decide +kernel)⟩

def strip373Box0 : CountCover :=
  ⟨⟨⟨(373/840), (187/420)⟩, ⟨(-89533/100000), (14529/20000)⟩, (3819/100000), (97281/100000), (15557/50000), (7443/20000), (22/625), (3819/100000), (4276105263763/4200000000000), ⟨(4968594681/10000000000), (2496938169/5000000000)⟩, ⟨(-223558365085077/500000000000000), (36278014657401/100000000000000)⟩⟩,
   [⟨⟨(373/840), (187/420)⟩, [strip373Cell0, strip373Cell1]⟩]⟩

theorem strip373Box0_checked : strip373Box0.check 16 = true := by decide +kernel

def strip373Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip373Box0, strip373Box0_checked⟩]

end Sharp.Step16.CountPlacement
