module

public import Seventeen.Cover.Strip301

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip301Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(43/120), (151/420)⟩, ⟨(1/4), (1/2)⟩, strip301From0.certified 0 (by decide +kernel)⟩

def strip301Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 1 (by decide +kernel)⟩

def strip301Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(43/120), (151/420)⟩, ⟨0, (1/4)⟩, strip301From0.certified 2 (by decide +kernel)⟩

def strip301Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(43/120), (151/420)⟩, ⟨(1/4), (1/2)⟩, strip301From0.certified 3 (by decide +kernel)⟩

def strip301Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 4 (by decide +kernel)⟩

def strip301Box0 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-30227/20000), (56677/50000)⟩, (6091/50000), (92521/100000), (18649/50000), (2251/4000), (6091/50000), (2609/25000), (168632359199/150000000000), ⟨(239755373/500000000), (1218175691/2500000000)⟩, ⟨(-36821796611857/50000000000000), (69042543638807/125000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell0, strip301Cell1, strip301Cell2, strip301Cell3, strip301Cell4]⟩]⟩

theorem strip301Box0_checked : strip301Box0.check 17 = true := by decide +kernel

def strip301Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip301Box0, strip301Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
