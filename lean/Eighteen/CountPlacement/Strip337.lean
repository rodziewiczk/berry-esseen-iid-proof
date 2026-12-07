module

public import Eighteen.Cover.Strip337

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip337Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(337/840), (169/420)⟩, ⟨(-1/2), 0⟩, strip337From0.certified 0 (by decide +kernel)⟩

def strip337Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 1 (by decide +kernel)⟩

def strip337Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(337/840), (169/420)⟩, ⟨(-1/2), 0⟩, strip337From0.certified 2 (by decide +kernel)⟩

def strip337Box0 : CountCover :=
  ⟨⟨⟨(337/840), (169/420)⟩, ⟨(-115669/100000), (11057/12500)⟩, (679/10000), (23913/25000), (32027/100000), (11317/25000), (679/10000), (1347/20000), (635092548733/600000000000), ⟨(196055779/400000000), (2471046053/5000000000)⟩, ⟨(-285823425904457/500000000000000), (27322356208021/62500000000000)⟩⟩,
   [⟨⟨(337/840), (169/420)⟩, [strip337Cell0, strip337Cell1, strip337Cell2]⟩]⟩

theorem strip337Box0_checked : strip337Box0.check 18 = true := by decide +kernel

def strip337Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip337Box0, strip337Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
