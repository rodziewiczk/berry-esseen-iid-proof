module

public import Eighteen.Cover.Strip308

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip308Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 0 (by decide +kernel)⟩

def strip308Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(11/30), (103/280)⟩, ⟨0, (1/2)⟩, strip308From0.certified 1 (by decide +kernel)⟩

def strip308Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 2 (by decide +kernel)⟩

def strip308Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(11/30), (103/280)⟩, ⟨0, (1/2)⟩, strip308From0.certified 3 (by decide +kernel)⟩

def strip308Box0 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(-8641/6250), (12951/12500)⟩, (1249/12500), (23509/25000), (34453/100000), (26069/50000), (1249/12500), (8867/100000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (4879440301/10000000000)⟩, ⟨(-42163243640941/62500000000000), (63193631338251/125000000000000)⟩⟩,
   [⟨⟨(11/30), (103/280)⟩, [strip308Cell0, strip308Cell1, strip308Cell2, strip308Cell3]⟩]⟩

theorem strip308Box0_checked : strip308Box0.check 18 = true := by decide +kernel

def strip308Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip308Box0, strip308Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
