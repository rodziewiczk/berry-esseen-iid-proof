module

public import Seventeen.Cover.Strip322

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip322Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 0 (by decide +kernel)⟩

def strip322Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 1 (by decide +kernel)⟩

def strip322Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 2 (by decide +kernel)⟩

def strip322Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 3 (by decide +kernel)⟩

def strip322Box0 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(-65573/50000), (49567/50000)⟩, (56/625), (47089/50000), (34211/100000), (49949/100000), (56/625), (1049/12500), (1299128675303/1200000000000), ⟨(303874003/625000000), (983739473/2000000000)⟩, ⟨(-64506748463029/100000000000000), (48761014458191/100000000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell0, strip322Cell1, strip322Cell2, strip322Cell3]⟩]⟩

theorem strip322Box0_checked : strip322Box0.check 17 = true := by decide +kernel

def strip322Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip322Box0, strip322Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
