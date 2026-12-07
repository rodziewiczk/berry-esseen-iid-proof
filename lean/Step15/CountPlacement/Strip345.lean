module

public import Step15.Cover.Strip345

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip345Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 0 (by decide +kernel)⟩

def strip345Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 1 (by decide +kernel)⟩

def strip345Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 2 (by decide +kernel)⟩

def strip345Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 3 (by decide +kernel)⟩

def strip345Box0 : CountCover :=
  ⟨⟨⟨(23/56), (173/420)⟩, ⟨(-24581/20000), (41541/100000)⟩, (7687/100000), (47153/50000), (35003/100000), (47487/100000), (189/2500), (7687/100000), (146640055257/140000000000), ⟨(2459817377/5000000000), (2486784549/5000000000)⟩, ⟨(-61127650998969/100000000000000), (103303516950009/500000000000000)⟩⟩,
   [⟨⟨(23/56), (173/420)⟩, [strip345Cell0, strip345Cell1]⟩]⟩

theorem strip345Box0_checked : strip345Box0.check 15 = true := by decide +kernel

def strip345Box1 : CountCover :=
  ⟨⟨⟨(23/56), (173/420)⟩, ⟨(2077/5000), (5181/6250)⟩, (2077/50000), (48403/50000), (623/2000), (43011/100000), (4079/100000), (2077/50000), (146640055257/140000000000), ⟨(2459817377/5000000000), (4949833961/10000000000)⟩, ⟨(5109040692029/25000000000000), (25645089751941/62500000000000)⟩⟩,
   [⟨⟨(23/56), (173/420)⟩, [strip345Cell2, strip345Cell3]⟩]⟩

theorem strip345Box1_checked : strip345Box1.check 15 = true := by decide +kernel

def strip345Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip345Box0, strip345Box0_checked⟩,
   ⟨strip345Box1, strip345Box1_checked⟩]

end Sharp.Step15.CountPlacement
