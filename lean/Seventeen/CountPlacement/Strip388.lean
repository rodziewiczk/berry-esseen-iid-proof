module

public import Seventeen.Cover.Strip388

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip388Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(97/210), (389/840)⟩, ⟨0, (1/2)⟩, strip388From0.certified 0 (by decide +kernel)⟩

def strip388Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(97/210), (389/840)⟩, ⟨(-1/2), 0⟩, strip388From0.certified 1 (by decide +kernel)⟩

def strip388Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(97/210), (389/840)⟩, ⟨0, (1/2)⟩, strip388From0.certified 2 (by decide +kernel)⟩

def strip388Box0 : CountCover :=
  ⟨⟨⟨(97/210), (389/840)⟩, ⟨(-74781/100000), (12641/20000)⟩, (2141/100000), (49261/50000), (30109/100000), (32089/100000), (1961/100000), (2141/100000), (8468861935579/8400000000000), ⟨(997093281/2000000000), (2499487199/5000000000)⟩, ⟨(-186914152228419/500000000000000), (31596017682559/100000000000000)⟩⟩,
   [⟨⟨(97/210), (389/840)⟩, [strip388Cell0, strip388Cell1, strip388Cell2]⟩]⟩

theorem strip388Box0_checked : strip388Box0.check 17 = true := by decide +kernel

def strip388Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip388Box0, strip388Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
