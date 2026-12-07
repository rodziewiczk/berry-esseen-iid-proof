module

public import Seventeen.Cover.Strip329

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip329Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 0 (by decide +kernel)⟩

def strip329Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 1 (by decide +kernel)⟩

def strip329Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 2 (by decide +kernel)⟩

def strip329Box0 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(-62573/50000), (5943/6250)⟩, (8083/100000), (47329/50000), (8371/25000), (48159/100000), (8083/100000), (3889/50000), (8566334111/8000000000), ⟨(976245643/2000000000), (4932292713/10000000000)⟩, ⟨(-308628351930549/500000000000000), (29312615593359/62500000000000)⟩⟩,
   [⟨⟨(47/120), (11/28)⟩, [strip329Cell0, strip329Cell1, strip329Cell2]⟩]⟩

theorem strip329Box0_checked : strip329Box0.check 17 = true := by decide +kernel

def strip329Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip329Box0, strip329Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
