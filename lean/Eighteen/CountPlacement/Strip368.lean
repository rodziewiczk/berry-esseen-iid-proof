module

public import Eighteen.Cover.Strip368

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip368Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(46/105), (123/280)⟩, ⟨0, (1/2)⟩, strip368From0.certified 0 (by decide +kernel)⟩

def strip368Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(46/105), (123/280)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 1 (by decide +kernel)⟩

def strip368Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(46/105), (123/280)⟩, ⟨0, (1/2)⟩, strip368From0.certified 2 (by decide +kernel)⟩

def strip368Box0 : CountCover :=
  ⟨⟨⟨(46/105), (123/280)⟩, ⟨(-90889/100000), (72767/100000)⟩, (799/20000), (97447/100000), (30471/100000), (37417/100000), (3727/100000), (799/20000), (715616870061/700000000000), ⟨(496153001/1000000000), (2492655311/5000000000)⟩, ⟨(-226554948561479/500000000000000), (181383049015537/500000000000000)⟩⟩,
   [⟨⟨(46/105), (123/280)⟩, [strip368Cell0, strip368Cell1, strip368Cell2]⟩]⟩

theorem strip368Box0_checked : strip368Box0.check 18 = true := by decide +kernel

def strip368Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip368Box0, strip368Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
