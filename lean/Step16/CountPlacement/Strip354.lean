module

public import Step16.Cover.Strip354

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip354Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(59/140), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 0 (by decide +kernel)⟩

def strip354Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 1 (by decide +kernel)⟩

def strip354Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(59/140), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 2 (by decide +kernel)⟩

def strip354Box0 : CountCover :=
  ⟨⟨⟨(59/140), (71/168)⟩, ⟨(-106389/100000), (8337/10000)⟩, (231/4000), (19181/20000), (16137/50000), (21319/50000), (2767/50000), (231/4000), (174121662691/168000000000), ⟨(4937879409/10000000000), (622019849/1250000000)⟩, ⟨(-66176069715261/125000000000000), (5185779481113/12500000000000)⟩⟩,
   [⟨⟨(59/140), (71/168)⟩, [strip354Cell0, strip354Cell1, strip354Cell2]⟩]⟩

theorem strip354Box0_checked : strip354Box0.check 16 = true := by decide +kernel

def strip354Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip354Box0, strip354Box0_checked⟩]

end Sharp.Step16.CountPlacement
