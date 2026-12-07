module

public import Seventeen.Cover.Strip390

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip390Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(13/28), (391/840)⟩, ⟨(-1/2), 0⟩, strip390From0.certified 0 (by decide +kernel)⟩

def strip390Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(13/28), (391/840)⟩, ⟨0, (1/2)⟩, strip390From0.certified 1 (by decide +kernel)⟩

def strip390Box0 : CountCover :=
  ⟨⟨⟨(13/28), (391/840)⟩, ⟨(-2919/4000), (7763/12500)⟩, (1941/100000), (19731/20000), (15023/50000), (6297/20000), (889/50000), (1941/100000), (1692047824027/1680000000000), ⟨(4987228587/10000000000), (78117167/156250000)⟩, ⟨(-228024010473/625000000000), (606423567421/1953125000000)⟩⟩,
   [⟨⟨(13/28), (391/840)⟩, [strip390Cell0, strip390Cell1]⟩]⟩

theorem strip390Box0_checked : strip390Box0.check 17 = true := by decide +kernel

def strip390Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip390Box0, strip390Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
