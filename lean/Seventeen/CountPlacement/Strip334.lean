module

public import Seventeen.Cover.Strip334

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip334Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 0 (by decide +kernel)⟩

def strip334Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 1 (by decide +kernel)⟩

def strip334Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 2 (by decide +kernel)⟩

def strip334Box0 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(-30227/25000), (92279/100000)⟩, (7483/100000), (94993/100000), (8257/25000), (23469/50000), (7483/100000), (917/12500), (357152507189/336000000000), ⟨(4894059057/10000000000), (1235319423/2500000000)⟩, ⟨(-37340000199021/62500000000000), (113994041035017/250000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell0, strip334Cell1, strip334Cell2]⟩]⟩

theorem strip334Box0_checked : strip334Box0.check 17 = true := by decide +kernel

def strip334Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip334Box0, strip334Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
