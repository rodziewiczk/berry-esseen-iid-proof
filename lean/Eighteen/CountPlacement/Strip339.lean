module

public import Eighteen.Cover.Strip339

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip339Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(113/280), (17/42)⟩, ⟨(-1/2), 0⟩, strip339From0.certified 0 (by decide +kernel)⟩

def strip339Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(113/280), (17/42)⟩, ⟨0, (1/2)⟩, strip339From0.certified 1 (by decide +kernel)⟩

def strip339Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(113/280), (17/42)⟩, ⟨(-1/2), 0⟩, strip339From0.certified 2 (by decide +kernel)⟩

def strip339Box0 : CountCover :=
  ⟨⟨⟨(113/280), (17/42)⟩, ⟨(-28527/25000), (17491/20000)⟩, (6583/100000), (23941/25000), (3191/10000), (4479/10000), (6583/100000), (411/6250), (221677561271/210000000000), ⟨(4906134227/10000000000), (2472786523/5000000000)⟩, ⟨(-70541181141621/125000000000000), (43251509073793/100000000000000)⟩⟩,
   [⟨⟨(113/280), (17/42)⟩, [strip339Cell0, strip339Cell1, strip339Cell2]⟩]⟩

theorem strip339Box0_checked : strip339Box0.check 18 = true := by decide +kernel

def strip339Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip339Box0, strip339Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
