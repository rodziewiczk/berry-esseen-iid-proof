module

public import Eighteen.Cover.Strip392

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip392Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(7/15), (131/280)⟩, ⟨0, (1/2)⟩, strip392From0.certified 0 (by decide +kernel)⟩

def strip392Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(7/15), (131/280)⟩, ⟨(-1/2), 0⟩, strip392From0.certified 1 (by decide +kernel)⟩

def strip392Box0 : CountCover :=
  ⟨⟨⟨(7/15), (131/280)⟩, ⟨(-70243/100000), (12039/20000)⟩, (1631/100000), (98919/100000), (743/2500), (15227/50000), (751/50000), (1631/100000), (1408699561123/1400000000000), ⟨(997775303/2000000000), (4998729317/10000000000)⟩, ⟨(-351125743414031/1000000000000000), (60179702247363/200000000000000)⟩⟩,
   [⟨⟨(7/15), (131/280)⟩, [strip392Cell0, strip392Cell1]⟩]⟩

theorem strip392Box0_checked : strip392Box0.check 18 = true := by decide +kernel

def strip392Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip392Box0, strip392Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
