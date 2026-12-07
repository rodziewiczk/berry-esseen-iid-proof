module

public import Step15.Cover.Strip390

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip390Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(13/28), (391/840)⟩, ⟨(-1/2), 0⟩, strip390From0.certified 0 (by decide +kernel)⟩

def strip390Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(13/28), (391/840)⟩, ⟨0, (1/2)⟩, strip390From0.certified 1 (by decide +kernel)⟩

def strip390Box0 : CountCover :=
  ⟨⟨⟨(13/28), (391/840)⟩, ⟨(-37801/50000), (64423/100000)⟩, (1113/50000), (49141/50000), (30749/100000), (8147/25000), (101/5000), (1113/50000), (1692047824027/1680000000000), ⟨(4987228587/10000000000), (5002920213/10000000000)⟩, ⟨(-189115386971613/500000000000000), (322303128882099/1000000000000000)⟩⟩,
   [⟨⟨(13/28), (391/840)⟩, [strip390Cell0, strip390Cell1]⟩]⟩

theorem strip390Box0_checked : strip390Box0.check 15 = true := by decide +kernel

def strip390Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip390Box0, strip390Box0_checked⟩]

end Sharp.Step15.CountPlacement
