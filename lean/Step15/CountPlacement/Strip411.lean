module

public import Step15.Cover.Strip411

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip411Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(137/280), (103/210)⟩, ⟨0, (1/2)⟩, strip411From0.certified 0 (by decide +kernel)⟩

def strip411Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(137/280), (103/210)⟩, ⟨(-1/2), 0⟩, strip411From0.certified 1 (by decide +kernel)⟩

def strip411Box0 : CountCover :=
  ⟨⟨⟨(137/280), (103/210)⟩, ⟨(-54993/100000), (25929/50000)⟩, (17/10000), (49929/50000), (6011/20000), (25583/100000), (1/625), (17/10000), (700381033013/700000000000), ⟨(4998851909/10000000000), (5000226299/10000000000)⟩, ⟨(-274977444860907/1000000000000000), (129650867706771/500000000000000)⟩⟩,
   [⟨⟨(137/280), (103/210)⟩, [strip411Cell0, strip411Cell1]⟩]⟩

theorem strip411Box0_checked : strip411Box0.check 15 = true := by decide +kernel

def strip411Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip411Box0, strip411Box0_checked⟩]

end Sharp.Step15.CountPlacement
