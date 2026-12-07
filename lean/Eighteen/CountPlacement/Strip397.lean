module

public import Eighteen.Cover.Strip397

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip397Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(397/840), (199/420)⟩, ⟨0, (1/2)⟩, strip397From0.certified 0 (by decide +kernel)⟩

def strip397Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(397/840), (199/420)⟩, ⟨(-1/2), 0⟩, strip397From0.certified 1 (by decide +kernel)⟩

def strip397Box0 : CountCover :=
  ⟨⟨⟨(397/840), (199/420)⟩, ⟨(-65709/100000), (28731/50000)⟩, (1139/100000), (49617/50000), (29621/100000), (361/1250), (527/50000), (1139/100000), (2108656720081/2100000000000), ⟨(998499441/2000000000), (249973417/500000000)⟩, ⟨(-16425503257653/50000000000000), (7181986243827/25000000000000)⟩⟩,
   [⟨⟨(397/840), (199/420)⟩, [strip397Cell0, strip397Cell1]⟩]⟩

theorem strip397Box0_checked : strip397Box0.check 18 = true := by decide +kernel

def strip397Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip397Box0, strip397Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
