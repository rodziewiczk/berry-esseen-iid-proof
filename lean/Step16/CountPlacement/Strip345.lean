module

public import Step16.Cover.Strip345

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip345Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 0 (by decide +kernel)⟩

def strip345Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 1 (by decide +kernel)⟩

def strip345Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 2 (by decide +kernel)⟩

def strip345Box0 : CountCover :=
  ⟨⟨⟨(23/56), (173/420)⟩, ⟨(-22911/20000), (22157/25000)⟩, (837/12500), (95227/100000), (32991/100000), (45093/100000), (3293/50000), (837/12500), (146640055257/140000000000), ⟨(2459817377/5000000000), (4964113507/10000000000)⟩, ⟨(-113732804558877/200000000000000), (109989862974599/250000000000000)⟩⟩,
   [⟨⟨(23/56), (173/420)⟩, [strip345Cell0, strip345Cell1, strip345Cell2]⟩]⟩

theorem strip345Box0_checked : strip345Box0.check 16 = true := by decide +kernel

def strip345Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip345Box0, strip345Box0_checked⟩]

end Sharp.Step16.CountPlacement
