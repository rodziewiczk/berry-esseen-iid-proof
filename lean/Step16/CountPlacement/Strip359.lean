module

public import Step16.Cover.Strip359

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip359Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 0 (by decide +kernel)⟩

def strip359Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 1 (by decide +kernel)⟩

def strip359Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 2 (by decide +kernel)⟩

def strip359Box0 : CountCover :=
  ⟨⟨⟨(359/840), (3/7)⟩, ⟨(-51003/50000), (8053/10000)⟩, (5269/100000), (96271/100000), (15961/50000), (41263/100000), (4981/100000), (5269/100000), (72168783643/70000000000), ⟨(2473491833/5000000000), (2490939001/5000000000)⟩, ⟨(-127045361868003/250000000000000), (20059531775053/50000000000000)⟩⟩,
   [⟨⟨(359/840), (3/7)⟩, [strip359Cell0, strip359Cell1, strip359Cell2]⟩]⟩

theorem strip359Box0_checked : strip359Box0.check 16 = true := by decide +kernel

def strip359Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip359Box0, strip359Box0_checked⟩]

end Sharp.Step16.CountPlacement
