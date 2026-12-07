module

public import Step15.Cover.Strip361

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip361Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 0 (by decide +kernel)⟩

def strip361Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 1 (by decide +kernel)⟩

def strip361Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 2 (by decide +kernel)⟩

def strip361Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 3 (by decide +kernel)⟩

def strip361Box0 : CountCover :=
  ⟨⟨⟨(361/840), (181/420)⟩, ⟨(-12847/12500), (10427/25000)⟩, (2677/50000), (47993/50000), (16251/50000), (8329/20000), (1259/25000), (2677/50000), (617357103431/600000000000), ⟨(1237605071/2500000000), (997600641/2000000000)⟩, ⟨(-12816175434927/25000000000000), (10401981883707/50000000000000)⟩⟩,
   [⟨⟨(361/840), (181/420)⟩, [strip361Cell0, strip361Cell1, strip361Cell2]⟩]⟩

theorem strip361Box0_checked : strip361Box0.check 15 = true := by decide +kernel

def strip361Box1 : CountCover :=
  ⟨⟨⟨(361/840), (181/420)⟩, ⟨(41707/100000), (75053/100000)⟩, (1483/50000), (9773/10000), (7613/25000), (7789/20000), (7/250), (1483/50000), (617357103431/600000000000), ⟨(1237605071/2500000000), (994403861/2000000000)⟩, ⟨(51616794696197/250000000000000), (74632992979633/200000000000000)⟩⟩,
   [⟨⟨(361/840), (181/420)⟩, [strip361Cell3]⟩]⟩

theorem strip361Box1_checked : strip361Box1.check 15 = true := by decide +kernel

def strip361Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip361Box0, strip361Box0_checked⟩,
   ⟨strip361Box1, strip361Box1_checked⟩]

end Sharp.Step15.CountPlacement
