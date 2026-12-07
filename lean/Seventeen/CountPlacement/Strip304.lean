module

public import Seventeen.Cover.Strip304

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip304Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 0 (by decide +kernel)⟩

def strip304Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 1 (by decide +kernel)⟩

def strip304Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 2 (by decide +kernel)⟩

def strip304Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 3 (by decide +kernel)⟩

def strip304Box0 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(-73931/50000), (110931/100000)⟩, (11623/100000), (46401/50000), (9183/25000), (27593/50000), (11623/100000), (5043/50000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (1219872291/2500000000)⟩, ⟨(-90186378345921/125000000000000), (135321653112921/250000000000000)⟩⟩,
   [⟨⟨(38/105), (61/168)⟩, [strip304Cell0, strip304Cell1, strip304Cell2, strip304Cell3]⟩]⟩

theorem strip304Box0_checked : strip304Box0.check 17 = true := by decide +kernel

def strip304Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip304Box0, strip304Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
