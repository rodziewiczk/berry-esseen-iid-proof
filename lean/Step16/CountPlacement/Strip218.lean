module

public import Step16.Cover.Strip218

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip218Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(109/420), (87328316759830339/336000000000000000)⟩, ⟨(-23/32), (-11/16)⟩, strip218From0.certified 0 (by decide +kernel)⟩

def strip218Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(87328316759830339/336000000000000000), (2082300798087159/8000000000000000)⟩, ⟨(-23/32), (-11/16)⟩, strip218From0.certified 1 (by decide +kernel)⟩

def strip218Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(109/420), (73/280)⟩, ⟨(-11/16), (-5/8)⟩, strip218From0.certified 2 (by decide +kernel)⟩

def strip218Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(109/420), (73/280)⟩, ⟨(-5/8), (-1/2)⟩, strip218From0.certified 3 (by decide +kernel)⟩

def strip218Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(109/420), (73/280)⟩, ⟨(-1/2), 0⟩, strip218From0.certified 4 (by decide +kernel)⟩

def strip218Box0 : CountCover :=
  ⟨⟨⟨(109/420), (73/280)⟩, ⟨(16869/50000), (148299/100000)⟩, (13941/50000), (10549/12500), (613/1000), (44277/50000), (13941/50000), (819/5000), (157234799014372112739039529755759907984013636267/116609815919947144248386857907328589244000000000), ⟨(4383733589/10000000000), (458441487/1000000000)⟩, ⟨(73949201912841/500000000000000), (67986414080613/100000000000000)⟩⟩,
   [⟨⟨(109/420), (87328316759830339/336000000000000000)⟩, [strip218Cell0, strip218Cell2, strip218Cell3, strip218Cell4]⟩,
    ⟨⟨(87328316759830339/336000000000000000), (2082300798087159/8000000000000000)⟩, [strip218Cell1, strip218Cell2, strip218Cell3, strip218Cell4]⟩,
    ⟨⟨(2082300798087159/8000000000000000), (73/280)⟩, [strip218Cell2, strip218Cell3, strip218Cell4]⟩]⟩

theorem strip218Box0_checked : strip218Box0.check 16 = true := by decide +kernel

def strip218Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip218Box0, strip218Box0_checked⟩]

end Sharp.Step16.CountPlacement
