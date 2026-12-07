module

public import Seventeen.Cover.Strip290

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip290Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/8)⟩, strip290From0.certified 0 (by decide +kernel)⟩

def strip290Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(29/84), (83/240)⟩, ⟨(1/8), (3/16)⟩, strip290From0.certified 1 (by decide +kernel)⟩

def strip290Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(83/240), (97/280)⟩, ⟨(1/8), (3/16)⟩, strip290From0.certified 2 (by decide +kernel)⟩

def strip290Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(29/84), (97/280)⟩, ⟨(-13/16), (-3/4)⟩, strip290From0.certified 3 (by decide +kernel)⟩

def strip290Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(29/84), (97/280)⟩, ⟨(-3/4), (-1/2)⟩, strip290From0.certified 4 (by decide +kernel)⟩

def strip290Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 5 (by decide +kernel)⟩

def strip290Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(29/84), (97/280)⟩, ⟨0, (1/4)⟩, strip290From0.certified 6 (by decide +kernel)⟩

def strip290Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(29/84), (97/280)⟩, ⟨(1/4), (1/2)⟩, strip290From0.certified 7 (by decide +kernel)⟩

def strip290Box0 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-166849/100000), (125359/100000)⟩, (3757/25000), (91087/100000), (20219/50000), (7647/12500), (3757/25000), (12203/100000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (1212579421/2500000000)⟩, ⟨(-202317663814429/250000000000000), (152007743637139/250000000000000)⟩⟩,
   [⟨⟨(29/84), (83/240)⟩, [strip290Cell0, strip290Cell1, strip290Cell3, strip290Cell4, strip290Cell5, strip290Cell6, strip290Cell7]⟩,
    ⟨⟨(83/240), (97/280)⟩, [strip290Cell0, strip290Cell2, strip290Cell3, strip290Cell4, strip290Cell5, strip290Cell6, strip290Cell7]⟩]⟩

theorem strip290Box0_checked : strip290Box0.check 17 = true := by decide +kernel

def strip290Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip290Box0, strip290Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
