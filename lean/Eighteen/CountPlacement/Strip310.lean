module

public import Eighteen.Cover.Strip310

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip310Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 0 (by decide +kernel)⟩

def strip310Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 1 (by decide +kernel)⟩

def strip310Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 2 (by decide +kernel)⟩

def strip310Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 3 (by decide +kernel)⟩

def strip310Box0 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(-136711/100000), (20507/20000)⟩, (4879/50000), (94147/100000), (6859/20000), (25817/50000), (4879/50000), (1747/20000), (773654783879/700000000000), ⟨(2412734309/5000000000), (4884495463/10000000000)⟩, ⟨(-667764259242193/1000000000000000), (100166348459741/200000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell0, strip310Cell1, strip310Cell2, strip310Cell3]⟩]⟩

theorem strip310Box0_checked : strip310Box0.check 18 = true := by decide +kernel

def strip310Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip310Box0, strip310Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
