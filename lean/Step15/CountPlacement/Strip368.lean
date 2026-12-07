module

public import Step15.Cover.Strip368

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip368Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(46/105), (123/280)⟩, ⟨0, (1/2)⟩, strip368From0.certified 0 (by decide +kernel)⟩

def strip368Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(46/105), (123/280)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 1 (by decide +kernel)⟩

def strip368Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(46/105), (123/280)⟩, ⟨(-1/2), 0⟩, strip368From0.certified 2 (by decide +kernel)⟩

def strip368Box0 : CountCover :=
  ⟨⟨⟨(46/105), (123/280)⟩, ⟨(-9621/10000), (8481/20000)⟩, (2293/50000), (1207/1250), (31971/100000), (2471/6250), (1061/25000), (2293/50000), (715616870061/700000000000), ⟨(496153001/1000000000), (4993707129/10000000000)⟩, ⟨(-48044456288109/100000000000000), (42351630161049/200000000000000)⟩⟩,
   [⟨⟨(46/105), (123/280)⟩, [strip368Cell0, strip368Cell1]⟩]⟩

theorem strip368Box0_checked : strip368Box0.check 15 = true := by decide +kernel

def strip368Box1 : CountCover :=
  ⟨⟨⟨(46/105), (123/280)⟩, ⟨(10601/25000), (3573/5000)⟩, (2367/100000), (98181/100000), (15071/50000), (37003/100000), (2211/100000), (2367/100000), (715616870061/700000000000), ⟨(496153001/1000000000), (4978873121/10000000000)⟩, ⟨(5259717963601/25000000000000), (17789513661333/50000000000000)⟩⟩,
   [⟨⟨(46/105), (123/280)⟩, [strip368Cell2]⟩]⟩

theorem strip368Box1_checked : strip368Box1.check 15 = true := by decide +kernel

def strip368Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip368Box0, strip368Box0_checked⟩,
   ⟨strip368Box1, strip368Box1_checked⟩]

end Sharp.Step15.CountPlacement
