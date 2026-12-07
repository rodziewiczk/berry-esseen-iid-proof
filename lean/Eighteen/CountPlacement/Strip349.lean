module

public import Eighteen.Cover.Strip349

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip349Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 0 (by decide +kernel)⟩

def strip349Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 1 (by decide +kernel)⟩

def strip349Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 2 (by decide +kernel)⟩

def strip349Box0 : CountCover :=
  ⟨⟨⟨(349/840), (5/12)⟩, ⟨(-53099/50000), (10297/12500)⟩, (2863/50000), (96337/100000), (31317/100000), (42357/100000), (5571/100000), (2863/50000), (125082829697/120000000000), ⟨(4928039423/10000000000), (1240555991/2500000000)⟩, ⟨(-65872282566109/125000000000000), (12774005039327/31250000000000)⟩⟩,
   [⟨⟨(349/840), (5/12)⟩, [strip349Cell0, strip349Cell1, strip349Cell2]⟩]⟩

theorem strip349Box0_checked : strip349Box0.check 18 = true := by decide +kernel

def strip349Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip349Box0, strip349Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
