module

public import Seventeen.Cover.Strip365

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip365Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 0 (by decide +kernel)⟩

def strip365Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 1 (by decide +kernel)⟩

def strip365Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 2 (by decide +kernel)⟩

def strip365Box0 : CountCover :=
  ⟨⟨⟨(73/168), (61/140)⟩, ⟨(-23713/25000), (15111/20000)⟩, (4443/100000), (12127/12500), (31031/100000), (19413/50000), (2079/50000), (4443/100000), (205007634357/200000000000), ⟨(77452239/156250000), (311549101/625000000)⟩, ⟨(-7387763832013/15625000000000), (4707818465211/12500000000000)⟩⟩,
   [⟨⟨(73/168), (61/140)⟩, [strip365Cell0, strip365Cell1, strip365Cell2]⟩]⟩

theorem strip365Box0_checked : strip365Box0.check 17 = true := by decide +kernel

def strip365Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip365Box0, strip365Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
