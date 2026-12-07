module

public import Eighteen.Cover.Strip347

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip347Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 0 (by decide +kernel)⟩

def strip347Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 1 (by decide +kernel)⟩

def strip347Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 2 (by decide +kernel)⟩

def strip347Box0 : CountCover :=
  ⟨⟨⟨(347/840), (29/70)⟩, ⟨(-4311/4000), (20849/25000)⟩, (5903/100000), (96221/100000), (31439/100000), (10717/25000), (5771/100000), (5903/100000), (731398650873/700000000000), ⟨(38467941/78125000), (1239789563/2500000000)⟩, ⟨(-5344732806093/10000000000000), (25848372598987/62500000000000)⟩⟩,
   [⟨⟨(347/840), (29/70)⟩, [strip347Cell0, strip347Cell1, strip347Cell2]⟩]⟩

theorem strip347Box0_checked : strip347Box0.check 18 = true := by decide +kernel

def strip347Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip347Box0, strip347Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
