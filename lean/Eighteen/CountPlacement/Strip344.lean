module

public import Eighteen.Cover.Strip344

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip344Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 0 (by decide +kernel)⟩

def strip344Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 1 (by decide +kernel)⟩

def strip344Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 2 (by decide +kernel)⟩

def strip344Box0 : CountCover :=
  ⟨⟨⟨(43/105), (23/56)⟩, ⟨(-27529/25000), (84893/100000)⟩, (769/12500), (1921/2000), (31597/100000), (43579/100000), (607/10000), (769/12500), (587296792963/560000000000), ⟨(1229364823/2500000000), (1238562269/2500000000)⟩, ⟨(-34096380703301/62500000000000), (105145266702217/250000000000000)⟩⟩,
   [⟨⟨(43/105), (23/56)⟩, [strip344Cell0, strip344Cell1, strip344Cell2]⟩]⟩

theorem strip344Box0_checked : strip344Box0.check 18 = true := by decide +kernel

def strip344Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip344Box0, strip344Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
