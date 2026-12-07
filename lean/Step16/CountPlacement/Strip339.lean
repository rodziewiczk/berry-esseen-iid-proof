module

public import Step16.Cover.Strip339

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip339Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(113/280), (17/42)⟩, ⟨(-1/2), 0⟩, strip339From0.certified 0 (by decide +kernel)⟩

def strip339Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(113/280), (17/42)⟩, ⟨0, (1/2)⟩, strip339From0.certified 1 (by decide +kernel)⟩

def strip339Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(113/280), (17/42)⟩, ⟨(-1/2), 0⟩, strip339From0.certified 2 (by decide +kernel)⟩

def strip339Box0 : CountCover :=
  ⟨⟨⟨(113/280), (17/42)⟩, ⟨(-60047/50000), (92257/100000)⟩, (7337/100000), (94759/100000), (33587/100000), (11689/25000), (7337/100000), (7307/100000), (221677561271/210000000000), ⟨(4906134227/10000000000), (1238737589/2500000000)⟩, ⟨(-74382476006683/125000000000000), (114282213748373/250000000000000)⟩⟩,
   [⟨⟨(113/280), (17/42)⟩, [strip339Cell0, strip339Cell1, strip339Cell2]⟩]⟩

theorem strip339Box0_checked : strip339Box0.check 16 = true := by decide +kernel

def strip339Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip339Box0, strip339Box0_checked⟩]

end Sharp.Step16.CountPlacement
