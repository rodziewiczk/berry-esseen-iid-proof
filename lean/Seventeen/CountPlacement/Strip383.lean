module

public import Seventeen.Cover.Strip383

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip383Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 0 (by decide +kernel)⟩

def strip383Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 1 (by decide +kernel)⟩

def strip383Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 2 (by decide +kernel)⟩

def strip383Box0 : CountCover :=
  ⟨⟨⟨(383/840), (16/35)⟩, ⟨(-9903/12500), (65923/100000)⟩, (529/20000), (98193/100000), (30277/100000), (33599/100000), (2423/100000), (529/20000), (25276697819/25000000000), ⟨(2490280141/5000000000), (156162209/312500000)⟩, ⟨(-1546474355727/3906250000000), (10294681303907/31250000000000)⟩⟩,
   [⟨⟨(383/840), (16/35)⟩, [strip383Cell0, strip383Cell1, strip383Cell2]⟩]⟩

theorem strip383Box0_checked : strip383Box0.check 17 = true := by decide +kernel

def strip383Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip383Box0, strip383Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
