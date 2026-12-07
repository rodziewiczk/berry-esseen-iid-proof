module

public import Eighteen.Cover.Strip379

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip379Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 0 (by decide +kernel)⟩

def strip379Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 1 (by decide +kernel)⟩

def strip379Box0 : CountCover :=
  ⟨⟨⟨(379/840), (19/42)⟩, ⟨(-16317/20000), (33549/50000)⟩, (117/4000), (3066/3125), (15037/50000), (8581/25000), (2693/100000), (117/4000), (141914912387/140000000000), ⟨(2488059637/5000000000), (4993570129/10000000000)⟩, ⟨(-81480083794893/200000000000000), (167529284257821/500000000000000)⟩⟩,
   [⟨⟨(379/840), (19/42)⟩, [strip379Cell0, strip379Cell1]⟩]⟩

theorem strip379Box0_checked : strip379Box0.check 18 = true := by decide +kernel

def strip379Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip379Box0, strip379Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
