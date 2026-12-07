module

public import Seventeen.Cover.Strip396

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip396Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(33/70), (397/840)⟩, ⟨(-1/2), 0⟩, strip396From0.certified 0 (by decide +kernel)⟩

def strip396Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(33/70), (397/840)⟩, ⟨0, (1/2)⟩, strip396From0.certified 1 (by decide +kernel)⟩

def strip396Box0 : CountCover :=
  ⟨⟨⟨(33/70), (397/840)⟩, ⟨(-67481/100000), (14693/25000)⟩, (1343/100000), (99053/100000), (934/3125), (14797/50000), (247/20000), (1343/100000), (1687570393997/1680000000000), ⟨(4991830059/10000000000), (5000402819/10000000000)⟩, ⟨(-337432182628939/1000000000000000), (73470918619567/250000000000000)⟩⟩,
   [⟨⟨(33/70), (397/840)⟩, [strip396Cell0, strip396Cell1]⟩]⟩

theorem strip396Box0_checked : strip396Box0.check 17 = true := by decide +kernel

def strip396Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip396Box0, strip396Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
