module

public import Seventeen.Cover.Strip347

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip347Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 0 (by decide +kernel)⟩

def strip347Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 1 (by decide +kernel)⟩

def strip347Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 2 (by decide +kernel)⟩

def strip347Box0 : CountCover :=
  ⟨⟨⟨(347/840), (29/70)⟩, ⟨(-54973/50000), (85179/100000)⟩, (6161/100000), (95847/100000), (641/2000), (43613/100000), (6021/100000), (6161/100000), (731398650873/700000000000), ⟨(38467941/78125000), (2481316077/5000000000)⟩, ⟨(-136405388700921/250000000000000), (211356022122783/500000000000000)⟩⟩,
   [⟨⟨(347/840), (29/70)⟩, [strip347Cell0, strip347Cell1, strip347Cell2]⟩]⟩

theorem strip347Box0_checked : strip347Box0.check 17 = true := by decide +kernel

def strip347Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip347Box0, strip347Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
