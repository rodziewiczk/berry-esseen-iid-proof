module

public import Step15.Cover.Strip396

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip396Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(33/70), (397/840)⟩, ⟨(-1/2), 0⟩, strip396From0.certified 0 (by decide +kernel)⟩

def strip396Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(33/70), (397/840)⟩, ⟨0, (1/2)⟩, strip396From0.certified 1 (by decide +kernel)⟩

def strip396Box0 : CountCover :=
  ⟨⟨⟨(33/70), (397/840)⟩, ⟨(-69849/100000), (15221/25000)⟩, (1607/100000), (98737/100000), (15251/50000), (15309/50000), (293/20000), (1607/100000), (1687570393997/1680000000000), ⟨(4991830059/10000000000), (1000643027/2000000000)⟩, ⟨(-69893914792923/200000000000000), (15230787513967/50000000000000)⟩⟩,
   [⟨⟨(33/70), (397/840)⟩, [strip396Cell0, strip396Cell1]⟩]⟩

theorem strip396Box0_checked : strip396Box0.check 15 = true := by decide +kernel

def strip396Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip396Box0, strip396Box0_checked⟩]

end Sharp.Step15.CountPlacement
