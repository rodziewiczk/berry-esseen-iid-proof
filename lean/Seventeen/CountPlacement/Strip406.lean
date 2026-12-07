module

public import Seventeen.Cover.Strip406

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip406Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(29/60), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 0 (by decide +kernel)⟩

def strip406Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(29/60), (407/840)⟩, ⟨0, (1/2)⟩, strip406From0.certified 1 (by decide +kernel)⟩

def strip406Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(2058707119225747/4250000000000000), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 2 (by decide +kernel)⟩

def strip406Box0 : CountCover :=
  ⟨⟨⟨(29/60), (407/840)⟩, ⟨(-1812/3125), (13259/25000)⟩, (19/5000), (49861/50000), (14837/50000), (5289/20000), (89/25000), (19/5000), (8412078179363/8400000000000), ⟨(99944429/200000000), (4999840167/10000000000)⟩, ⟨(-2264927595651/7812500000000), (66292880774253/250000000000000)⟩⟩,
   [⟨⟨(29/60), (2058707119225747/4250000000000000)⟩, [strip406Cell0, strip406Cell1]⟩,
    ⟨⟨(2058707119225747/4250000000000000), (407/840)⟩, [strip406Cell0, strip406Cell1, strip406Cell2]⟩]⟩

theorem strip406Box0_checked : strip406Box0.check 17 = true := by decide +kernel

def strip406Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip406Box0, strip406Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
