module

public import Seventeen.Cover.Strip337

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip337Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 0 (by decide +kernel)⟩

def strip337Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(337/840), (169/420)⟩, ⟨(-1/2), 0⟩, strip337From0.certified 1 (by decide +kernel)⟩

def strip337Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 2 (by decide +kernel)⟩

def strip337Box0 : CountCover :=
  ⟨⟨⟨(337/840), (169/420)⟩, ⟨(-23677/20000), (22657/25000)⟩, (7133/100000), (95191/100000), (16403/50000), (23073/50000), (7133/100000), (7071/100000), (635092548733/600000000000), ⟨(196055779/400000000), (4946376491/10000000000)⟩, ⟨(-117115356177407/200000000000000), (112070052156587/250000000000000)⟩⟩,
   [⟨⟨(337/840), (169/420)⟩, [strip337Cell0, strip337Cell1, strip337Cell2]⟩]⟩

theorem strip337Box0_checked : strip337Box0.check 17 = true := by decide +kernel

def strip337Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip337Box0, strip337Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
