module

public import Seventeen.Cover.Strip321

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip321Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 0 (by decide +kernel)⟩

def strip321Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 1 (by decide +kernel)⟩

def strip321Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 2 (by decide +kernel)⟩

def strip321Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(81370140445711/212500000000000), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 3 (by decide +kernel)⟩

def strip321Box0 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-33007/25000), (4987/5000)⟩, (9091/100000), (23527/25000), (6861/20000), (50203/100000), (9091/100000), (2121/25000), (650626020487/600000000000), ⟨(971822399/2000000000), (1229167747/2500000000)⟩, ⟨(-40571139825229/62500000000000), (6129859554289/12500000000000)⟩⟩,
   [⟨⟨(107/280), (81370140445711/212500000000000)⟩, [strip321Cell0, strip321Cell1, strip321Cell2]⟩,
    ⟨⟨(81370140445711/212500000000000), (23/60)⟩, [strip321Cell0, strip321Cell1, strip321Cell2, strip321Cell3]⟩]⟩

theorem strip321Box0_checked : strip321Box0.check 17 = true := by decide +kernel

def strip321Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip321Box0, strip321Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
