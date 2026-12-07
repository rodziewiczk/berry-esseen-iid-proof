module

public import Eighteen.Cover.Strip403

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip403Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(403/840), (101/210)⟩, ⟨0, (1/2)⟩, strip403From0.certified 0 (by decide +kernel)⟩

def strip403Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(403/840), (101/210)⟩, ⟨(-1/2), 0⟩, strip403From0.certified 1 (by decide +kernel)⟩

def strip403Box0 : CountCover :=
  ⟨⟨⟨(403/840), (101/210)⟩, ⟨(-60113/100000), (54093/100000)⟩, (279/50000), (3113/3125), (14759/50000), (27057/100000), (261/50000), (279/50000), (70152510097/70000000000), ⟨(1248975629/2500000000), (999894371/2000000000)⟩, ⟨(-60106650323923/200000000000000), (54087286210503/200000000000000)⟩⟩,
   [⟨⟨(403/840), (101/210)⟩, [strip403Cell0, strip403Cell1]⟩]⟩

theorem strip403Box0_checked : strip403Box0.check 18 = true := by decide +kernel

def strip403Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip403Box0, strip403Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
