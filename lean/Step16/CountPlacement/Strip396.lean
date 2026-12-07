module

public import Step16.Cover.Strip396

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip396Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(33/70), (397/840)⟩, ⟨0, (1/2)⟩, strip396From0.certified 0 (by decide +kernel)⟩

def strip396Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(33/70), (397/840)⟩, ⟨(-1/2), 0⟩, strip396From0.certified 1 (by decide +kernel)⟩

def strip396Box0 : CountCover :=
  ⟨⟨⟨(33/70), (397/840)⟩, ⟨(-68533/100000), (14927/25000)⟩, (293/20000), (3091/3125), (377/1250), (1503/5000), (671/50000), (293/20000), (1687570393997/1680000000000), ⟨(4991830059/10000000000), (500165881/1000000000)⟩, ⟨(-34277868322573/100000000000000), (7465976105687/25000000000000)⟩⟩,
   [⟨⟨(33/70), (397/840)⟩, [strip396Cell0, strip396Cell1]⟩]⟩

theorem strip396Box0_checked : strip396Box0.check 16 = true := by decide +kernel

def strip396Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip396Box0, strip396Box0_checked⟩]

end Sharp.Step16.CountPlacement
