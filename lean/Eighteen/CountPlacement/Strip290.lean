module

public import Eighteen.Cover.Strip290

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip290Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/2)⟩, strip290From0.certified 0 (by decide +kernel)⟩

def strip290Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 1 (by decide +kernel)⟩

def strip290Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(29/84), (97/280)⟩, ⟨0, (1/4)⟩, strip290From0.certified 2 (by decide +kernel)⟩

def strip290Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(29/84), (97/280)⟩, ⟨(1/4), (1/2)⟩, strip290From0.certified 3 (by decide +kernel)⟩

def strip290Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 4 (by decide +kernel)⟩

def strip290Box0 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-153161/100000), (22883/20000)⟩, (387/3125), (92957/100000), (36877/100000), (7171/12500), (387/3125), (203/2000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (2415035281/5000000000)⟩, ⟨(-369889218673241/500000000000000), (55263252335123/100000000000000)⟩⟩,
   [⟨⟨(29/84), (97/280)⟩, [strip290Cell0, strip290Cell1, strip290Cell2, strip290Cell3, strip290Cell4]⟩]⟩

theorem strip290Box0_checked : strip290Box0.check 18 = true := by decide +kernel

def strip290Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip290Box0, strip290Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
