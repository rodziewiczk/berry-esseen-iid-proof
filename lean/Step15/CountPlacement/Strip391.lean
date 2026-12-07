module

public import Step15.Cover.Strip391

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip391Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(391/840), (7/15)⟩, ⟨(-1/2), 0⟩, strip391From0.certified 0 (by decide +kernel)⟩

def strip391Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(391/840), (7/15)⟩, ⟨0, (1/2)⟩, strip391From0.certified 1 (by decide +kernel)⟩

def strip391Box0 : CountCover :=
  ⟨⟨⟨(391/840), (7/15)⟩, ⟨(-37323/50000), (63831/100000)⟩, (53/2500), (49179/50000), (30699/100000), (3227/10000), (77/4000), (53/2500), (15100260167/15000000000), ⟨(199522673/400000000), (500302131/1000000000)⟩, ⟨(-18672776435313/50000000000000), (31934785323861/100000000000000)⟩⟩,
   [⟨⟨(391/840), (7/15)⟩, [strip391Cell0, strip391Cell1]⟩]⟩

theorem strip391Box0_checked : strip391Box0.check 15 = true := by decide +kernel

def strip391Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip391Box0, strip391Box0_checked⟩]

end Sharp.Step15.CountPlacement
