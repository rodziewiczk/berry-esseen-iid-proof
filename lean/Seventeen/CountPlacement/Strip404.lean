module

public import Seventeen.Cover.Strip404

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip404Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(101/210), (27/56)⟩, ⟨(-1/2), 0⟩, strip404From0.certified 0 (by decide +kernel)⟩

def strip404Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(101/210), (27/56)⟩, ⟨0, (1/2)⟩, strip404From0.certified 1 (by decide +kernel)⟩

def strip404Box0 : CountCover :=
  ⟨⟨⟨(101/210), (27/56)⟩, ⟨(-14981/25000), (1694/3125)⟩, (71/12500), (24897/25000), (743/2500), (2707/10000), (53/10000), (71/12500), (280536113269/280000000000), ⟨(1249092641/2500000000), (5000152399/10000000000)⟩, ⟨(-74907283089419/250000000000000), (4235129081953/15625000000000)⟩⟩,
   [⟨⟨(101/210), (27/56)⟩, [strip404Cell0, strip404Cell1]⟩]⟩

theorem strip404Box0_checked : strip404Box0.check 17 = true := by decide +kernel

def strip404Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip404Box0, strip404Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
