module

public import Eighteen.Cover.Strip388

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip388Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(97/210), (389/840)⟩, ⟨(-1/2), 0⟩, strip388From0.certified 0 (by decide +kernel)⟩

def strip388Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(97/210), (389/840)⟩, ⟨0, (1/2)⟩, strip388From0.certified 1 (by decide +kernel)⟩

def strip388Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(97/210), (389/840)⟩, ⟨(-1/2), 0⟩, strip388From0.certified 2 (by decide +kernel)⟩

def strip388Box0 : CountCover :=
  ⟨⟨⟨(97/210), (389/840)⟩, ⟨(-73801/100000), (1247/2000)⟩, (2031/100000), (24667/25000), (2983/10000), (3167/10000), (373/20000), (2031/100000), (8468861935579/8400000000000), ⟨(997093281/2000000000), (4997663173/10000000000)⟩, ⟨(-368832539830573/1000000000000000), (6232085976731/20000000000000)⟩⟩,
   [⟨⟨(97/210), (389/840)⟩, [strip388Cell0, strip388Cell1, strip388Cell2]⟩]⟩

theorem strip388Box0_checked : strip388Box0.check 18 = true := by decide +kernel

def strip388Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip388Box0, strip388Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
