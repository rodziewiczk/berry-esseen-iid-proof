module

public import Step16.Cover.Strip322

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip322Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 0 (by decide +kernel)⟩

def strip322Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 1 (by decide +kernel)⟩

def strip322Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 2 (by decide +kernel)⟩

def strip322Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 3 (by decide +kernel)⟩

def strip322Box0 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(-35659/25000), (108341/100000)⟩, (1061/10000), (92871/100000), (37/100), (3303/6250), (1061/10000), (9873/100000), (1299128675303/1200000000000), ⟨(303874003/625000000), (2466254749/5000000000)⟩, ⟨(-87944178094591/125000000000000), (267196505761409/500000000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell0, strip322Cell1, strip322Cell2, strip322Cell3]⟩]⟩

theorem strip322Box0_checked : strip322Box0.check 16 = true := by decide +kernel

def strip322Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip322Box0, strip322Box0_checked⟩]

end Sharp.Step16.CountPlacement
