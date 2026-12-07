module

public import Seventeen.Cover.Strip368

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip368Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(46/105), (373014921127297/850000000000000)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 0 (by decide +kernel)⟩

def strip368Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(46/105), (123/280)⟩, ⟨0, (1/2)⟩, strip368From0.certified 1 (by decide +kernel)⟩

def strip368Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(46/105), (123/280)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 2 (by decide +kernel)⟩

def strip368Box0 : CountCover :=
  ⟨⟨⟨(46/105), (123/280)⟩, ⟨(-9229/10000), (1849/2500)⟩, (1037/25000), (97211/100000), (30873/100000), (18993/50000), (193/5000), (1037/25000), (715616870061/700000000000), ⟨(496153001/1000000000), (2493761093/5000000000)⟩, ⟨(-23014921127297/50000000000000), (4610964260957/12500000000000)⟩⟩,
   [⟨⟨(46/105), (373014921127297/850000000000000)⟩, [strip368Cell0, strip368Cell1, strip368Cell2]⟩,
    ⟨⟨(373014921127297/850000000000000), (123/280)⟩, [strip368Cell1, strip368Cell2]⟩]⟩

theorem strip368Box0_checked : strip368Box0.check 17 = true := by decide +kernel

def strip368Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip368Box0, strip368Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
