module

public import Step16.Cover.Strip388

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip388Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(97/210), (389/840)⟩, ⟨0, (1/2)⟩, strip388From0.certified 0 (by decide +kernel)⟩

def strip388Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(97/210), (389/840)⟩, ⟨(-1/2), 0⟩, strip388From0.certified 1 (by decide +kernel)⟩

def strip388Box0 : CountCover :=
  ⟨⟨⟨(97/210), (389/840)⟩, ⟨(-3039/4000), (16063/25000)⟩, (71/3125), (98347/100000), (7607/25000), (16299/50000), (259/12500), (71/3125), (8468861935579/8400000000000), ⟨(997093281/2000000000), (19533517/39062500)⟩, ⟨(-59362358163/156250000000), (313766883571/976562500000)⟩⟩,
   [⟨⟨(97/210), (389/840)⟩, [strip388Cell0, strip388Cell1]⟩]⟩

theorem strip388Box0_checked : strip388Box0.check 16 = true := by decide +kernel

def strip388Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip388Box0, strip388Box0_checked⟩]

end Sharp.Step16.CountPlacement
