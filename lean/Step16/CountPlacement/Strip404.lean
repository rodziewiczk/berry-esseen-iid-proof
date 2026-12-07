module

public import Step16.Cover.Strip404

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip404Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(101/210), (27/56)⟩, ⟨0, (1/2)⟩, strip404From0.certified 0 (by decide +kernel)⟩

def strip404Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(101/210), (27/56)⟩, ⟨(-1/2), 0⟩, strip404From0.certified 1 (by decide +kernel)⟩

def strip404Box0 : CountCover :=
  ⟨⟨⟨(101/210), (27/56)⟩, ⟨(-60863/100000), (55059/100000)⟩, (137/20000), (24869/25000), (14979/50000), (6861/25000), (159/25000), (137/20000), (280536113269/280000000000), ⟨(1249092641/2500000000), (1250273089/2500000000)⟩, ⟨(-76095371015807/250000000000000), (68838786007251/250000000000000)⟩⟩,
   [⟨⟨(101/210), (27/56)⟩, [strip404Cell0, strip404Cell1]⟩]⟩

theorem strip404Box0_checked : strip404Box0.check 16 = true := by decide +kernel

def strip404Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip404Box0, strip404Box0_checked⟩]

end Sharp.Step16.CountPlacement
