module

public import Seventeen.Cover.Strip341

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip341Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 0 (by decide +kernel)⟩

def strip341Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 1 (by decide +kernel)⟩

def strip341Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 2 (by decide +kernel)⟩

def strip341Box0 : CountCover :=
  ⟨⟨⟨(341/840), (57/140)⟩, ⟨(-57511/50000), (17689/20000)⟩, (6713/100000), (47727/50000), (8121/25000), (11291/25000), (3341/50000), (6713/100000), (368481612833/350000000000), ⟨(306922123/625000000), (1238260813/2500000000)⟩, ⟨(-71213617616443/125000000000000), (21903595521157/50000000000000)⟩⟩,
   [⟨⟨(341/840), (57/140)⟩, [strip341Cell0, strip341Cell1, strip341Cell2]⟩]⟩

theorem strip341Box0_checked : strip341Box0.check 17 = true := by decide +kernel

def strip341Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip341Box0, strip341Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
