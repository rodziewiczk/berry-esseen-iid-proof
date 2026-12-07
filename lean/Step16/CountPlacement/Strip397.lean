module

public import Step16.Cover.Strip397

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip397Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(397/840), (199/420)⟩, ⟨0, (1/2)⟩, strip397From0.certified 0 (by decide +kernel)⟩

def strip397Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(397/840), (199/420)⟩, ⟨(-1/2), 0⟩, strip397From0.certified 1 (by decide +kernel)⟩

def strip397Box0 : CountCover :=
  ⟨⟨⟨(397/840), (199/420)⟩, ⟨(-13517/20000), (59131/100000)⟩, (341/25000), (98983/100000), (30131/100000), (29731/100000), (313/25000), (341/25000), (2108656720081/2100000000000), ⟨(998499441/2000000000), (5001665313/10000000000)⟩, ⟨(-67607510035821/200000000000000), (295753471623003/1000000000000000)⟩⟩,
   [⟨⟨(397/840), (199/420)⟩, [strip397Cell0, strip397Cell1]⟩]⟩

theorem strip397Box0_checked : strip397Box0.check 16 = true := by decide +kernel

def strip397Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip397Box0, strip397Box0_checked⟩]

end Sharp.Step16.CountPlacement
