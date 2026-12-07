module

public import Seventeen.Cover.Strip389

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip389Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(389/840), (13/28)⟩, ⟨(-1/2), 0⟩, strip389From0.certified 0 (by decide +kernel)⟩

def strip389Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(389/840), (13/28)⟩, ⟨0, (1/2)⟩, strip389From0.certified 1 (by decide +kernel)⟩

def strip389Box0 : CountCover :=
  ⟨⟨⟨(389/840), (13/28)⟩, ⟨(-591/800), (62651/100000)⟩, (2041/100000), (98589/100000), (15041/50000), (7949/25000), (1869/100000), (2041/100000), (70537315089/70000000000), ⟨(997272357/2000000000), (199970029/400000000)⟩, ⟨(-118182287139/320000000000), (12528322286879/40000000000000)⟩⟩,
   [⟨⟨(389/840), (13/28)⟩, [strip389Cell0, strip389Cell1]⟩]⟩

theorem strip389Box0_checked : strip389Box0.check 17 = true := by decide +kernel

def strip389Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip389Box0, strip389Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
