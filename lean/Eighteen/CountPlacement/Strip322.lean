module

public import Eighteen.Cover.Strip322

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip322Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 0 (by decide +kernel)⟩

def strip322Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 1 (by decide +kernel)⟩

def strip322Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 2 (by decide +kernel)⟩

def strip322Box0 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(-127369/100000), (48077/50000)⟩, (8391/100000), (94813/100000), (16571/50000), (48809/100000), (8391/100000), (7887/100000), (1299128675303/1200000000000), ⟨(303874003/625000000), (4912503599/10000000000)⟩, ⟨(-625700670901031/1000000000000000), (236178435529123/500000000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell0, strip322Cell1, strip322Cell2]⟩]⟩

theorem strip322Box0_checked : strip322Box0.check 18 = true := by decide +kernel

def strip322Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip322Box0, strip322Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
