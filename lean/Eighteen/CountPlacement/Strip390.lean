module

public import Eighteen.Cover.Strip390

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip390Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(13/28), (116111302299999/250000000000000)⟩, ⟨(-1/2), 0⟩, strip390From0.certified 0 (by decide +kernel)⟩

def strip390Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(13/28), (391/840)⟩, ⟨0, (1/2)⟩, strip390From0.certified 1 (by decide +kernel)⟩

def strip390Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(13/28), (391/840)⟩, ⟨(-1/2), 0⟩, strip390From0.certified 2 (by decide +kernel)⟩

def strip390Box0 : CountCover :=
  ⟨⟨⟨(13/28), (391/840)⟩, ⟨(-18007/25000), (2451/4000)⟩, (183/10000), (98793/100000), (29767/100000), (15527/50000), (1683/100000), (183/10000), (1692047824027/1680000000000), ⟨(4987228587/10000000000), (2499123713/5000000000)⟩, ⟨(-45001720699991/125000000000000), (6125352220563/20000000000000)⟩⟩,
   [⟨⟨(13/28), (116111302299999/250000000000000)⟩, [strip390Cell0, strip390Cell1, strip390Cell2]⟩,
    ⟨⟨(116111302299999/250000000000000), (391/840)⟩, [strip390Cell1, strip390Cell2]⟩]⟩

theorem strip390Box0_checked : strip390Box0.check 18 = true := by decide +kernel

def strip390Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip390Box0, strip390Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
