module

public import Eighteen.Cover.Strip378

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip378Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 0 (by decide +kernel)⟩

def strip378Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(9/20), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 1 (by decide +kernel)⟩

def strip378Box0 : CountCover :=
  ⟨⟨⟨(9/20), (379/840)⟩, ⟨(-82441/100000), (8453/12500)⟩, (1513/50000), (98051/100000), (15057/50000), (8651/25000), (1393/50000), (1513/50000), (4260371963639/4200000000000), ⟨(994987437/2000000000), (4992982491/10000000000)⟩, ⟨(-411626469540531/1000000000000000), (42205680996423/125000000000000)⟩⟩,
   [⟨⟨(9/20), (379/840)⟩, [strip378Cell0, strip378Cell1]⟩]⟩

theorem strip378Box0_checked : strip378Box0.check 18 = true := by decide +kernel

def strip378Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip378Box0, strip378Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
