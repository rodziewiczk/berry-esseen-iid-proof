module

public import Step16.Cover.Strip329

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip329Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 0 (by decide +kernel)⟩

def strip329Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(47/120), (11/28)⟩, ⟨0, (1/2)⟩, strip329From0.certified 1 (by decide +kernel)⟩

def strip329Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(47/120), (11/28)⟩, ⟨(-1/2), 0⟩, strip329From0.certified 2 (by decide +kernel)⟩

def strip329Box0 : CountCover :=
  ⟨⟨⟨(47/120), (11/28)⟩, ⟨(-130283/100000), (24797/25000)⟩, (11/125), (2934/3125), (34871/100000), (1552/3125), (11/125), (4221/50000), (8566334111/8000000000), ⟨(976245643/2000000000), (2469921093/5000000000)⟩, ⟨(-321788729759319/500000000000000), (61246633343121/125000000000000)⟩⟩,
   [⟨⟨(47/120), (11/28)⟩, [strip329Cell0, strip329Cell1, strip329Cell2]⟩]⟩

theorem strip329Box0_checked : strip329Box0.check 16 = true := by decide +kernel

def strip329Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip329Box0, strip329Box0_checked⟩]

end Sharp.Step16.CountPlacement
