module

public import Step16.Cover.Strip321

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip321Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 0 (by decide +kernel)⟩

def strip321Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 1 (by decide +kernel)⟩

def strip321Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 2 (by decide +kernel)⟩

def strip321Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 3 (by decide +kernel)⟩

def strip321Box0 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-148443/100000), (112951/100000)⟩, (357/3125), (11551/12500), (9549/25000), (54287/100000), (357/3125), (2119/20000), (650626020487/600000000000), ⟨(971822399/2000000000), (1233716157/2500000000)⟩, ⟨(-183136527493551/250000000000000), (139349473649307/250000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell0, strip321Cell1, strip321Cell2, strip321Cell3]⟩]⟩

theorem strip321Box0_checked : strip321Box0.check 16 = true := by decide +kernel

def strip321Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip321Box0, strip321Box0_checked⟩]

end Sharp.Step16.CountPlacement
