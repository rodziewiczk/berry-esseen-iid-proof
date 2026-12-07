module

public import Seventeen.Cover.Strip303

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip303Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 0 (by decide +kernel)⟩

def strip303Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 1 (by decide +kernel)⟩

def strip303Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 2 (by decide +kernel)⟩

def strip303Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 3 (by decide +kernel)⟩

def strip303Box0 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(-148909/100000), (55849/50000)⟩, (5901/50000), (92713/100000), (3687/10000), (11109/20000), (5901/50000), (5097/50000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (975442583/2000000000)⟩, ⟨(-145252179591947/200000000000000), (54477492817967/100000000000000)⟩⟩,
   [⟨⟨(101/280), (38/105)⟩, [strip303Cell0, strip303Cell1, strip303Cell2, strip303Cell3]⟩]⟩

theorem strip303Box0_checked : strip303Box0.check 17 = true := by decide +kernel

def strip303Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip303Box0, strip303Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
