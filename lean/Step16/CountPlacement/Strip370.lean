module

public import Step16.Cover.Strip370

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip370Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(37/84), (53/120)⟩, ⟨(-1/2), 0⟩, strip370From0.certified 0 (by decide +kernel)⟩

def strip370Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(37/84), (53/120)⟩, ⟨0, (1/2)⟩, strip370From0.certified 1 (by decide +kernel)⟩

def strip370Box0 : CountCover :=
  ⟨⟨⟨(37/84), (53/120)⟩, ⟨(-23059/25000), (74331/100000)⟩, (4133/100000), (48533/50000), (31279/100000), (19049/50000), (239/6250), (4133/100000), (38271769693/37500000000), ⟨(4964442729/10000000000), (4991796743/10000000000)⟩, ⟨(-115105841096837/250000000000000), (371045243703933/1000000000000000)⟩⟩,
   [⟨⟨(37/84), (53/120)⟩, [strip370Cell0, strip370Cell1]⟩]⟩

theorem strip370Box0_checked : strip370Box0.check 16 = true := by decide +kernel

def strip370Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip370Box0, strip370Box0_checked⟩]

end Sharp.Step16.CountPlacement
