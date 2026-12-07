module

public import Step16.Cover.Strip333

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip333Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 0 (by decide +kernel)⟩

def strip333Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 1 (by decide +kernel)⟩

def strip333Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 2 (by decide +kernel)⟩

def strip333Box0 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(-62951/50000), (96153/100000)⟩, (4081/50000), (94261/100000), (137/400), (48439/100000), (4081/50000), (7953/100000), (93142164529/87500000000), ⟨(611444191/1250000000), (4945901239/10000000000)⟩, ⟨(-311349428896289/500000000000000), (475563241833567/1000000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell0, strip333Cell1, strip333Cell2]⟩]⟩

theorem strip333Box0_checked : strip333Box0.check 16 = true := by decide +kernel

def strip333Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip333Box0, strip333Box0_checked⟩]

end Sharp.Step16.CountPlacement
