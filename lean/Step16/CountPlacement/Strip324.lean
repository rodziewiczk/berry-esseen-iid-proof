module

public import Step16.Cover.Strip324

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip324Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(27/70), (1545157902282641/4000000000000000)⟩, ⟨0, (1/2)⟩, strip324From0.certified 0 (by decide +kernel)⟩

def strip324Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 1 (by decide +kernel)⟩

def strip324Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 2 (by decide +kernel)⟩

def strip324Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 3 (by decide +kernel)⟩

def strip324Box0 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(-34489/25000), (104791/100000)⟩, (397/4000), (93253/100000), (9031/25000), (51689/100000), (397/4000), (2331/25000), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (4933686169/10000000000)⟩, ⟨(-170157902282641/250000000000000), (517005907335679/1000000000000000)⟩⟩,
   [⟨⟨(27/70), (1545157902282641/4000000000000000)⟩, [strip324Cell0, strip324Cell1, strip324Cell2, strip324Cell3]⟩,
    ⟨⟨(1545157902282641/4000000000000000), (65/168)⟩, [strip324Cell1, strip324Cell2, strip324Cell3]⟩]⟩

theorem strip324Box0_checked : strip324Box0.check 16 = true := by decide +kernel

def strip324Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip324Box0, strip324Box0_checked⟩]

end Sharp.Step16.CountPlacement
