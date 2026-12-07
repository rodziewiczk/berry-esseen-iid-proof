module

public import Seventeen.Cover.Strip317

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip317Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 0 (by decide +kernel)⟩

def strip317Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 1 (by decide +kernel)⟩

def strip317Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 2 (by decide +kernel)⟩

def strip317Box0 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(-5421/4000), (51073/50000)⟩, (9629/100000), (3753/4000), (34783/100000), (51167/100000), (9629/100000), (2209/25000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (4908352267/10000000000)⟩, ⟨(-26608177639407/40000000000000), (250684275332491/500000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell0, strip317Cell1, strip317Cell2]⟩]⟩

theorem strip317Box0_checked : strip317Box0.check 17 = true := by decide +kernel

def strip317Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip317Box0, strip317Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
