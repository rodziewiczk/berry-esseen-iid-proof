module

public import Seventeen.Cover.Strip343

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip343Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 0 (by decide +kernel)⟩

def strip343Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 1 (by decide +kernel)⟩

def strip343Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 2 (by decide +kernel)⟩

def strip343Box0 : CountCover :=
  ⟨⟨⟨(49/120), (43/105)⟩, ⟨(-7083/6250), (1747/2000)⟩, (6529/100000), (47793/50000), (32359/100000), (22313/50000), (6461/100000), (6529/100000), (1102582540849/1050000000000), ⟨(2457627017/5000000000), (619544499/1250000000)⟩, ⟨(-4388233686417/7812500000000), (1082344239753/2500000000000)⟩⟩,
   [⟨⟨(49/120), (43/105)⟩, [strip343Cell0, strip343Cell1, strip343Cell2]⟩]⟩

theorem strip343Box0_checked : strip343Box0.check 17 = true := by decide +kernel

def strip343Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip343Box0, strip343Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
