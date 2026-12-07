module

public import Step15.Cover.Strip397

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip397Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(397/840), (199/420)⟩, ⟨(-1/2), 0⟩, strip397From0.certified 0 (by decide +kernel)⟩

def strip397Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(397/840), (199/420)⟩, ⟨0, (1/2)⟩, strip397From0.certified 1 (by decide +kernel)⟩

def strip397Box0 : CountCover :=
  ⟨⟨⟨(397/840), (199/420)⟩, ⟨(-68891/100000), (30151/50000)⟩, (1509/100000), (24703/25000), (6093/20000), (30277/100000), (11/800), (1509/100000), (2108656720081/2100000000000), ⟨(998499441/2000000000), (2501599783/5000000000)⟩, ⟨(-172337710650653/500000000000000), (75425735057233/250000000000000)⟩⟩,
   [⟨⟨(397/840), (199/420)⟩, [strip397Cell0, strip397Cell1]⟩]⟩

theorem strip397Box0_checked : strip397Box0.check 15 = true := by decide +kernel

def strip397Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip397Box0, strip397Box0_checked⟩]

end Sharp.Step15.CountPlacement
