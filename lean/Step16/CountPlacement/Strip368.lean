module

public import Step16.Cover.Strip368

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip368Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(46/105), (123/280)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 0 (by decide +kernel)⟩

def strip368Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(46/105), (123/280)⟩, ⟨0, (1/2)⟩, strip368From0.certified 1 (by decide +kernel)⟩

def strip368Box0 : CountCover :=
  ⟨⟨⟨(46/105), (123/280)⟩, ⟨(-3761/4000), (75453/100000)⟩, (4341/100000), (48461/50000), (1961/6250), (38673/100000), (4029/100000), (4341/100000), (715616870061/700000000000), ⟨(496153001/1000000000), (2495129759/5000000000)⟩, ⟨(-9384183023599/20000000000000), (188265025705827/500000000000000)⟩⟩,
   [⟨⟨(46/105), (123/280)⟩, [strip368Cell0, strip368Cell1]⟩]⟩

theorem strip368Box0_checked : strip368Box0.check 16 = true := by decide +kernel

def strip368Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip368Box0, strip368Box0_checked⟩]

end Sharp.Step16.CountPlacement
