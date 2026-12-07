module

public import Eighteen.Cover.Strip354

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip354Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(59/140), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 0 (by decide +kernel)⟩

def strip354Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 1 (by decide +kernel)⟩

def strip354Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(7603138262562479/18000000000000000), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 2 (by decide +kernel)⟩

def strip354Box0 : CountCover :=
  ⟨⟨⟨(59/140), (71/168)⟩, ⟨(-6391/6250), (79861/100000)⟩, (661/12500), (773/800), (3883/12500), (10273/25000), (5077/100000), (661/12500), (174121662691/168000000000), ⟨(4937879409/10000000000), (4969406061/10000000000)⟩, ⟨(-31759474135851/62500000000000), (396861737437521/1000000000000000)⟩⟩,
   [⟨⟨(59/140), (7603138262562479/18000000000000000)⟩, [strip354Cell0, strip354Cell1]⟩,
    ⟨⟨(7603138262562479/18000000000000000), (71/168)⟩, [strip354Cell0, strip354Cell1, strip354Cell2]⟩]⟩

theorem strip354Box0_checked : strip354Box0.check 18 = true := by decide +kernel

def strip354Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip354Box0, strip354Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
