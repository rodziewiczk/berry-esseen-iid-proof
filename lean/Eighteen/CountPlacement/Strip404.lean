module

public import Eighteen.Cover.Strip404

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip404Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(101/210), (27/56)⟩, ⟨0, (1/2)⟩, strip404From0.certified 0 (by decide +kernel)⟩

def strip404Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(101/210), (27/56)⟩, ⟨(-1/2), 0⟩, strip404From0.certified 1 (by decide +kernel)⟩

def strip404Box0 : CountCover :=
  ⟨⟨⟨(101/210), (27/56)⟩, ⟨(-59161/100000), (53519/100000)⟩, (463/100000), (99681/100000), (2951/10000), (13373/50000), (433/100000), (463/100000), (280536113269/280000000000), ⟨(1249092641/2500000000), (4999383409/10000000000)⟩, ⟨(-295768521859849/1000000000000000), (267562000666271/1000000000000000)⟩⟩,
   [⟨⟨(101/210), (27/56)⟩, [strip404Cell0, strip404Cell1]⟩]⟩

theorem strip404Box0_checked : strip404Box0.check 18 = true := by decide +kernel

def strip404Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip404Box0, strip404Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
