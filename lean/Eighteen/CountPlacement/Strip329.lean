module

public import Eighteen.Cover.Strip329

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip329Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 0 (by decide +kernel)⟩

def strip329Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 1 (by decide +kernel)⟩

def strip329Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 2 (by decide +kernel)⟩

def strip329Cell3 : CountRectangle :=
  ⟨3, 8, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 3 (by decide +kernel)⟩

def strip329Box0 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(-30479/25000), (46263/50000)⟩, (477/6250), (95203/100000), (8141/25000), (47191/100000), (477/6250), (46/625), (8566334111/8000000000), ⟨(976245643/2000000000), (1231768059/2500000000)⟩, ⟨(-37543058670261/62500000000000), (56985285713517/125000000000000)⟩⟩,
   [⟨⟨(47/120), (11/28)⟩, [strip329Cell0, strip329Cell1, strip329Cell2, strip329Cell3]⟩]⟩

theorem strip329Box0_checked : strip329Box0.check 18 = true := by decide +kernel

def strip329Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip329Box0, strip329Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
