module

public import Seventeen.Cover.Strip398

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip398Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(199/420), (19/40)⟩, ⟨(-1/2), 0⟩, strip398From0.certified 0 (by decide +kernel)⟩

def strip398Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(199/420), (19/40)⟩, ⟨0, (1/2)⟩, strip398From0.certified 1 (by decide +kernel)⟩

def strip398Box0 : CountCover :=
  ⟨⟨⟨(199/420), (19/40)⟩, ⟨(-32809/50000), (11529/20000)⟩, (573/50000), (99187/100000), (2983/10000), (14469/50000), (529/50000), (573/50000), (100375547947/100000000000), ⟨(4993135877/10000000000), (5000491153/10000000000)⟩, ⟨(-164061114238777/500000000000000), (57650662502937/200000000000000)⟩⟩,
   [⟨⟨(199/420), (19/40)⟩, [strip398Cell0, strip398Cell1]⟩]⟩

theorem strip398Box0_checked : strip398Box0.check 17 = true := by decide +kernel

def strip398Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip398Box0, strip398Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
