module

public import Seventeen.Cover.Strip310

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip310Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 0 (by decide +kernel)⟩

def strip310Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 1 (by decide +kernel)⟩

def strip310Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 2 (by decide +kernel)⟩

def strip310Box0 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(-141929/100000), (26663/25000)⟩, (5321/50000), (93299/100000), (8929/25000), (26601/50000), (5321/50000), (1897/20000), (773654783879/700000000000), ⟨(2412734309/5000000000), (489307519/1000000000)⟩, ⟨(-69446926864151/100000000000000), (13046406379097/25000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell0, strip310Cell1, strip310Cell2]⟩]⟩

theorem strip310Box0_checked : strip310Box0.check 17 = true := by decide +kernel

def strip310Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip310Box0, strip310Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
