module

public import Eighteen.Cover.Strip341

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip341Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 0 (by decide +kernel)⟩

def strip341Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 1 (by decide +kernel)⟩

def strip341Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 2 (by decide +kernel)⟩

def strip341Box0 : CountCover :=
  ⟨⟨⟨(341/840), (57/140)⟩, ⟨(-112511/100000), (3457/4000)⟩, (6407/100000), (95879/100000), (7939/25000), (44321/100000), (6377/100000), (6407/100000), (368481612833/350000000000), ⟨(306922123/625000000), (2474555493/5000000000)⟩, ⟨(-278414713072923/500000000000000), (8554538339301/20000000000000)⟩⟩,
   [⟨⟨(341/840), (57/140)⟩, [strip341Cell0, strip341Cell1, strip341Cell2]⟩]⟩

theorem strip341Box0_checked : strip341Box0.check 18 = true := by decide +kernel

def strip341Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip341Box0, strip341Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
