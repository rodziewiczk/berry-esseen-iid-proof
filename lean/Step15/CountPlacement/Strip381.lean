module

public import Step15.Cover.Strip381

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip381Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 0 (by decide +kernel)⟩

def strip381Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(127/280), (191/420)⟩, ⟨(-1/2), 0⟩, strip381From0.certified 1 (by decide +kernel)⟩

def strip381Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(127/280), (191/420)⟩, ⟨0, (1/2)⟩, strip381From0.certified 2 (by decide +kernel)⟩

def strip381Box0 : CountCover :=
  ⟨⟨⟨(127/280), (191/420)⟩, ⟨(-94737/100000), (2471/3125)⟩, (1063/25000), (97137/100000), (8323/25000), (38893/100000), (461/12500), (1063/25000), (4251819283849/4200000000000), ⟨(4978397209/10000000000), (1251968903/2500000000)⟩, ⟨(-118607777963511/250000000000000), (3093615159313/7812500000000)⟩⟩,
   [⟨⟨(127/280), (191/420)⟩, [strip381Cell0, strip381Cell1, strip381Cell2]⟩]⟩

theorem strip381Box0_checked : strip381Box0.check 15 = true := by decide +kernel

def strip381Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip381Box0, strip381Box0_checked⟩]

end Sharp.Step15.CountPlacement
