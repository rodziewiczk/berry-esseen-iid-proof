module

public import Seventeen.Cover.Strip399

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip399Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(19/40), (10/21)⟩, ⟨(-1/2), 0⟩, strip399From0.certified 0 (by decide +kernel)⟩

def strip399Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(19/40), (10/21)⟩, ⟨0, (1/2)⟩, strip399From0.certified 1 (by decide +kernel)⟩

def strip399Box0 : CountCover :=
  ⟨⟨⟨(19/40), (10/21)⟩, ⟨(-1617/2500), (57079/100000)⟩, (131/12500), (99253/100000), (29807/100000), (14311/50000), (969/100000), (131/12500), (70238410737/70000000000), ⟨(624218261/1250000000), (1250123937/2500000000)⟩, ⟨(-2021450406129/6250000000000), (71355824200023/250000000000000)⟩⟩,
   [⟨⟨(19/40), (10/21)⟩, [strip399Cell0, strip399Cell1]⟩]⟩

theorem strip399Box0_checked : strip399Box0.check 17 = true := by decide +kernel

def strip399Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip399Box0, strip399Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
