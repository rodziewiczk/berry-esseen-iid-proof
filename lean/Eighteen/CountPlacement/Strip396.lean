module

public import Eighteen.Cover.Strip396

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip396Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(33/70), (397/840)⟩, ⟨0, (1/2)⟩, strip396From0.certified 0 (by decide +kernel)⟩

def strip396Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(33/70), (397/840)⟩, ⟨(-1/2), 0⟩, strip396From0.certified 1 (by decide +kernel)⟩

def strip396Box0 : CountCover :=
  ⟨⟨⟨(33/70), (397/840)⟩, ⟨(-2082/3125), (14503/25000)⟩, (309/25000), (99171/100000), (29647/100000), (7301/25000), (1143/100000), (309/25000), (1687570393997/1680000000000), ⟨(4991830059/10000000000), (2499684731/5000000000)⟩, ⟨(-2602171804971/7812500000000), (36252927653693/125000000000000)⟩⟩,
   [⟨⟨(33/70), (397/840)⟩, [strip396Cell0, strip396Cell1]⟩]⟩

theorem strip396Box0_checked : strip396Box0.check 18 = true := by decide +kernel

def strip396Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip396Box0, strip396Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
