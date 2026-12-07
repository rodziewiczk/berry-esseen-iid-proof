module

public import Eighteen.Cover.Strip408

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip408Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(17/35), (409/840)⟩, ⟨0, (1/2)⟩, strip408From0.certified 0 (by decide +kernel)⟩

def strip408Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(17/35), (409/840)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 1 (by decide +kernel)⟩

def strip408Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(242892576663089/500000000000000), (409/840)⟩, ⟨0, (1/2)⟩, strip408From0.certified 2 (by decide +kernel)⟩

def strip408Box0 : CountCover :=
  ⟨⟨⟨(17/35), (409/840)⟩, ⟨(-55293/100000), (25593/50000)⟩, (11/12500), (49969/50000), (5893/20000), (637/2500), (83/100000), (11/12500), (2102161579187/2100000000000), ⟨(4997958767/10000000000), (2499386943/5000000000)⟩, ⟨(-138198602239299/500000000000000), (63966810032199/250000000000000)⟩⟩,
   [⟨⟨(17/35), (242892576663089/500000000000000)⟩, [strip408Cell0, strip408Cell1]⟩,
    ⟨⟨(242892576663089/500000000000000), (409/840)⟩, [strip408Cell0, strip408Cell1, strip408Cell2]⟩]⟩

theorem strip408Box0_checked : strip408Box0.check 18 = true := by decide +kernel

def strip408Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip408Box0, strip408Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
