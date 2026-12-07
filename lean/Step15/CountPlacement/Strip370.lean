module

public import Step15.Cover.Strip370

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip370Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(37/84), (53/120)⟩, ⟨0, (1/2)⟩, strip370From0.certified 0 (by decide +kernel)⟩

def strip370Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(37/84), (53/120)⟩, ⟨(-1/2), 0⟩, strip370From0.certified 1 (by decide +kernel)⟩

def strip370Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(37/84), (53/120)⟩, ⟨(-1/2), 0⟩, strip370From0.certified 2 (by decide +kernel)⟩

def strip370Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(37/84), (53/120)⟩, ⟨0, (1/2)⟩, strip370From0.certified 3 (by decide +kernel)⟩

def strip370Box0 : CountCover :=
  ⟨⟨⟨(37/84), (53/120)⟩, ⟨(-47157/50000), (8481/20000)⟩, (109/2500), (96723/100000), (15917/50000), (19459/50000), (4027/100000), (109/2500), (38271769693/37500000000), ⟨(4964442729/10000000000), (2497518213/5000000000)⟩, ⟨(-117775466370441/250000000000000), (21181451964453/100000000000000)⟩⟩,
   [⟨⟨(37/84), (53/120)⟩, [strip370Cell0, strip370Cell1]⟩]⟩

theorem strip370Box0_checked : strip370Box0.check 15 = true := by decide +kernel

def strip370Box1 : CountCover :=
  ⟨⟨⟨(37/84), (53/120)⟩, ⟨(10601/25000), (2836/3125)⟩, (4649/100000), (12119/12500), (17433/50000), (10867/25000), (1031/25000), (4649/100000), (38271769693/37500000000), ⟨(4964442729/10000000000), (999392927/2000000000)⟩, ⟨(52628057370129/250000000000000), (708569585243/1562500000000)⟩⟩,
   [⟨⟨(37/84), (53/120)⟩, [strip370Cell2, strip370Cell3]⟩]⟩

theorem strip370Box1_checked : strip370Box1.check 15 = true := by decide +kernel

def strip370Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip370Box0, strip370Box0_checked⟩,
   ⟨strip370Box1, strip370Box1_checked⟩]

end Sharp.Step15.CountPlacement
