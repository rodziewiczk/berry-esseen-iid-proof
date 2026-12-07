module

public import Step16.Cover.Strip363

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip363Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 0 (by decide +kernel)⟩

def strip363Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 1 (by decide +kernel)⟩

def strip363Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 2 (by decide +kernel)⟩

def strip363Box0 : CountCover :=
  ⟨⟨⟨(121/280), (13/30)⟩, ⟨(-12309/12500), (39133/50000)⟩, (4857/100000), (96561/100000), (31661/100000), (5013/12500), (4551/100000), (4857/100000), (154042069811/150000000000), ⟨(4953740083/10000000000), (2492945951/5000000000)⟩, ⟨(-30685671710859/62500000000000), (97556453900483/250000000000000)⟩⟩,
   [⟨⟨(121/280), (13/30)⟩, [strip363Cell0, strip363Cell1, strip363Cell2]⟩]⟩

theorem strip363Box0_checked : strip363Box0.check 16 = true := by decide +kernel

def strip363Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip363Box0, strip363Box0_checked⟩]

end Sharp.Step16.CountPlacement
