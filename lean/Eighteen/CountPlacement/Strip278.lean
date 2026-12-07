module

public import Eighteen.Cover.Strip278

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip278Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/4)⟩, strip278From0.certified 0 (by decide +kernel)⟩

def strip278Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(139/420), (93/280)⟩, ⟨(1/4), (1/2)⟩, strip278From0.certified 1 (by decide +kernel)⟩

def strip278Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 2 (by decide +kernel)⟩

def strip278Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(139/420), (93/280)⟩, ⟨0, (1/4)⟩, strip278From0.certified 3 (by decide +kernel)⟩

def strip278Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(139/420), (93/280)⟩, ⟨(1/4), (1/2)⟩, strip278From0.certified 4 (by decide +kernel)⟩

def strip278Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 5 (by decide +kernel)⟩

def strip278Box0 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-32889/20000), (6151/5000)⟩, (2877/20000), (23023/25000), (19587/50000), (12247/20000), (2877/20000), (5557/50000), (3307527551989/2800000000000), ⟨(294097469/625000000), (2396954559/5000000000)⟩, ⟨(-78833438490951/100000000000000), (14743667492409/25000000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell0, strip278Cell1, strip278Cell2, strip278Cell3, strip278Cell4, strip278Cell5]⟩]⟩

theorem strip278Box0_checked : strip278Box0.check 18 = true := by decide +kernel

def strip278Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip278Box0, strip278Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
