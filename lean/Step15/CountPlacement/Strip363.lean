module

public import Step15.Cover.Strip363

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip363Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 0 (by decide +kernel)⟩

def strip363Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 1 (by decide +kernel)⟩

def strip363Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 2 (by decide +kernel)⟩

def strip363Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 3 (by decide +kernel)⟩

def strip363Box0 : CountCover :=
  ⟨⟨⟨(121/280), (13/30)⟩, ⟨(-100893/100000), (10427/25000)⟩, (5133/100000), (12019/12500), (16179/50000), (41019/100000), (961/20000), (5133/100000), (154042069811/150000000000), ⟨(4953740083/10000000000), (4989765081/10000000000)⟩, ⟨(-503432368317333/1000000000000000), (52028280499587/250000000000000)⟩⟩,
   [⟨⟨(121/280), (13/30)⟩, [strip363Cell0, strip363Cell1, strip363Cell2]⟩]⟩

theorem strip363Box0_checked : strip363Box0.check 15 = true := by decide +kernel

def strip363Box1 : CountCover :=
  ⟨⟨⟨(121/280), (13/30)⟩, ⟨(41707/100000), (14817/20000)⟩, (88/3125), (19569/20000), (7593/25000), (7683/20000), (2649/100000), (88/3125), (154042069811/150000000000), ⟨(4953740083/10000000000), (621782831/1250000000)⟩, ⟨(206605637641681/1000000000000000), (9212956206927/25000000000000)⟩⟩,
   [⟨⟨(121/280), (13/30)⟩, [strip363Cell3]⟩]⟩

theorem strip363Box1_checked : strip363Box1.check 15 = true := by decide +kernel

def strip363Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip363Box0, strip363Box0_checked⟩,
   ⟨strip363Box1, strip363Box1_checked⟩]

end Sharp.Step15.CountPlacement
