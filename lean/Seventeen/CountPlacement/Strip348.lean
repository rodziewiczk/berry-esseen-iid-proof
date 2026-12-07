module

public import Seventeen.Cover.Strip348

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip348Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 0 (by decide +kernel)⟩

def strip348Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 1 (by decide +kernel)⟩

def strip348Box0 : CountCover :=
  ⟨⟨⟨(29/70), (349/840)⟩, ⟨(-54553/50000), (42323/50000)⟩, (607/10000), (11989/12500), (31999/100000), (21687/50000), (5913/100000), (607/10000), (876621195139/840000000000), ⟨(4925982757/10000000000), (2482067253/5000000000)⟩, ⟨(-135404214852909/250000000000000), (105048532348719/250000000000000)⟩⟩,
   [⟨⟨(29/70), (349/840)⟩, [strip348Cell0, strip348Cell1]⟩]⟩

theorem strip348Box0_checked : strip348Box0.check 17 = true := by decide +kernel

def strip348Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip348Box0, strip348Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
