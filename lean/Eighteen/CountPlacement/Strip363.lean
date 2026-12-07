module

public import Eighteen.Cover.Strip363

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip363Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 0 (by decide +kernel)⟩

def strip363Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 1 (by decide +kernel)⟩

def strip363Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 2 (by decide +kernel)⟩

def strip363Box0 : CountCover :=
  ⟨⟨⟨(121/280), (13/30)⟩, ⟨(-95007/100000), (4707/6250)⟩, (1117/25000), (1943/2000), (30677/100000), (9687/25000), (4203/100000), (1117/25000), (154042069811/150000000000), ⟨(4953740083/10000000000), (4980339123/10000000000)⟩, ⟨(-473167079058861/1000000000000000), (23442456251961/62500000000000)⟩⟩,
   [⟨⟨(121/280), (13/30)⟩, [strip363Cell0, strip363Cell1, strip363Cell2]⟩]⟩

theorem strip363Box0_checked : strip363Box0.check 18 = true := by decide +kernel

def strip363Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip363Box0, strip363Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
