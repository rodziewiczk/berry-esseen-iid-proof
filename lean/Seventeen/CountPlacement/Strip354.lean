module

public import Seventeen.Cover.Strip354

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip354Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 0 (by decide +kernel)⟩

def strip354Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(59/140), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 1 (by decide +kernel)⟩

def strip354Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 2 (by decide +kernel)⟩

def strip354Box0 : CountCover :=
  ⟨⟨⟨(59/140), (71/168)⟩, ⟨(-104109/100000), (40713/50000)⟩, (5507/100000), (96303/100000), (15811/50000), (41809/100000), (2639/50000), (5507/100000), (174121662691/168000000000), ⟨(4937879409/10000000000), (994488009/2000000000)⟩, ⟨(-103535152128981/200000000000000), (40488590310417/100000000000000)⟩⟩,
   [⟨⟨(59/140), (71/168)⟩, [strip354Cell0, strip354Cell1, strip354Cell2]⟩]⟩

theorem strip354Box0_checked : strip354Box0.check 17 = true := by decide +kernel

def strip354Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip354Box0, strip354Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
