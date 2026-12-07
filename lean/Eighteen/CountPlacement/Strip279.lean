module

public import Eighteen.Cover.Strip279

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip279Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/4)⟩, strip279From0.certified 0 (by decide +kernel)⟩

def strip279Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(93/280), (1/3)⟩, ⟨(1/4), (1/2)⟩, strip279From0.certified 1 (by decide +kernel)⟩

def strip279Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 2 (by decide +kernel)⟩

def strip279Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(93/280), (1/3)⟩, ⟨0, (1/4)⟩, strip279From0.certified 3 (by decide +kernel)⟩

def strip279Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(93/280), (1/3)⟩, ⟨(1/4), (1/2)⟩, strip279From0.certified 4 (by decide +kernel)⟩

def strip279Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 5 (by decide +kernel)⟩

def strip279Box0 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-163411/100000), (24443/20000)⟩, (14197/100000), (3687/4000), (19463/50000), (30453/50000), (14197/100000), (11021/100000), (11785113019/10000000000), ⟨(294363707/625000000), (191878897/400000000)⟩, ⟨(-31355122437667/40000000000000), (4690095879371/8000000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell0, strip279Cell1, strip279Cell2, strip279Cell3, strip279Cell4, strip279Cell5]⟩]⟩

theorem strip279Box0_checked : strip279Box0.check 18 = true := by decide +kernel

def strip279Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip279Box0, strip279Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
