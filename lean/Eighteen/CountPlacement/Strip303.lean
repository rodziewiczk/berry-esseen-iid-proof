module

public import Eighteen.Cover.Strip303

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip303Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 0 (by decide +kernel)⟩

def strip303Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 1 (by decide +kernel)⟩

def strip303Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 2 (by decide +kernel)⟩

def strip303Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 3 (by decide +kernel)⟩

def strip303Box0 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(-35571/25000), (21293/20000)⟩, (10613/100000), (23437/25000), (1096/3125), (53573/100000), (10613/100000), (4611/50000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (4866475279/10000000000)⟩, ⟨(-173105392149309/250000000000000), (103621858115747/200000000000000)⟩⟩,
   [⟨⟨(101/280), (38/105)⟩, [strip303Cell0, strip303Cell1, strip303Cell2, strip303Cell3]⟩]⟩

theorem strip303Box0_checked : strip303Box0.check 18 = true := by decide +kernel

def strip303Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip303Box0, strip303Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
