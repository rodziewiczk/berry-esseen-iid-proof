module

public import Step16.Cover.Strip374

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip374Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(187/420), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 0 (by decide +kernel)⟩

def strip374Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(187/420), (25/56)⟩, ⟨0, (1/2)⟩, strip374From0.certified 1 (by decide +kernel)⟩

def strip374Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(2231216730249/5000000000000), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 2 (by decide +kernel)⟩

def strip374Box0 : CountCover :=
  ⟨⟨⟨(187/420), (25/56)⟩, ⟨(-22161/25000), (721/1000)⟩, (3719/100000), (12169/12500), (621/2000), (36921/100000), (1711/50000), (3719/100000), (284854009/280000000), ⟨(2484960431/5000000000), (156079431/312500000)⟩, ⟨(-3458876270391/7812500000000), (112533269751/312500000000)⟩⟩,
   [⟨⟨(187/420), (2231216730249/5000000000000)⟩, [strip374Cell0, strip374Cell1]⟩,
    ⟨⟨(2231216730249/5000000000000), (25/56)⟩, [strip374Cell0, strip374Cell1, strip374Cell2]⟩]⟩

theorem strip374Box0_checked : strip374Box0.check 16 = true := by decide +kernel

def strip374Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip374Box0, strip374Box0_checked⟩]

end Sharp.Step16.CountPlacement
