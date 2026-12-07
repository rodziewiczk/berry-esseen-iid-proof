module

public import Eighteen.Cover.Strip362

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip362Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 0 (by decide +kernel)⟩

def strip362Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 1 (by decide +kernel)⟩

def strip362Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 2 (by decide +kernel)⟩

def strip362Box0 : CountCover :=
  ⟨⟨⟨(181/420), (121/280)⟩, ⟨(-95817/100000), (37907/50000)⟩, (4559/100000), (97091/100000), (7679/25000), (19509/50000), (4299/100000), (4559/100000), (2878200491169/2800000000000), ⟨(4952094771/10000000000), (4979238757/10000000000)⟩, ⟨(-477095719979469/1000000000000000), (188748003561599/500000000000000)⟩⟩,
   [⟨⟨(181/420), (121/280)⟩, [strip362Cell0, strip362Cell1, strip362Cell2]⟩]⟩

theorem strip362Box0_checked : strip362Box0.check 18 = true := by decide +kernel

def strip362Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip362Box0, strip362Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
