module

public import Seventeen.Cover.Strip327

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip327Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(109/280), (414092093818921/1062500000000000)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 0 (by decide +kernel)⟩

def strip327Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 1 (by decide +kernel)⟩

def strip327Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(109/280), (41/105)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 2 (by decide +kernel)⟩

def strip327Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 3 (by decide +kernel)⟩

def strip327Box0 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(-31727/25000), (96283/100000)⟩, (4167/50000), (47259/50000), (6741/20000), (24357/50000), (4167/50000), (249/3125), (563884889/525000000), ⟨(975176593/2000000000), (1232139623/2500000000)⟩, ⟨(-39092093818921/62500000000000), (118634099321309/250000000000000)⟩⟩,
   [⟨⟨(109/280), (414092093818921/1062500000000000)⟩, [strip327Cell0, strip327Cell1, strip327Cell2, strip327Cell3]⟩,
    ⟨⟨(414092093818921/1062500000000000), (41/105)⟩, [strip327Cell1, strip327Cell2, strip327Cell3]⟩]⟩

theorem strip327Box0_checked : strip327Box0.check 17 = true := by decide +kernel

def strip327Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip327Box0, strip327Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
