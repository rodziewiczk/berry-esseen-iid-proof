module

public import Step16.Cover.Strip313

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip313Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(313/840), (1492752622166827/4000000000000000)⟩, ⟨0, (1/4)⟩, strip313From0.certified 0 (by decide +kernel)⟩

def strip313Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(313/840), (157/420)⟩, ⟨(1/4), (1/2)⟩, strip313From0.certified 1 (by decide +kernel)⟩

def strip313Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 2 (by decide +kernel)⟩

def strip313Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 3 (by decide +kernel)⟩

def strip313Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 4 (by decide +kernel)⟩

def strip313Box0 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(-146797/100000), (7523/20000)⟩, (5731/50000), (2886/3125), (2331/6250), (10899/20000), (5731/50000), (10291/100000), (923397013619/840000000000), ⟨(2417509529/5000000000), (1227903991/2500000000)⟩, ⟨(-180252622166827/250000000000000), (9237521724293/50000000000000)⟩⟩,
   [⟨⟨(313/840), (1492752622166827/4000000000000000)⟩, [strip313Cell0, strip313Cell1, strip313Cell2, strip313Cell3]⟩,
    ⟨⟨(1492752622166827/4000000000000000), (157/420)⟩, [strip313Cell1, strip313Cell2, strip313Cell3]⟩]⟩

theorem strip313Box0_checked : strip313Box0.check 16 = true := by decide +kernel

def strip313Box1 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(18807/50000), (100197/100000)⟩, (7331/100000), (95083/100000), (16829/50000), (50877/100000), (7331/100000), (6649/100000), (923397013619/840000000000), ⟨(2417509529/5000000000), (977052381/2000000000)⟩, ⟨(45466101711903/250000000000000), (97897717419057/200000000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell4]⟩]⟩

theorem strip313Box1_checked : strip313Box1.check 16 = true := by decide +kernel

def strip313Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip313Box0, strip313Box0_checked⟩,
   ⟨strip313Box1, strip313Box1_checked⟩]

end Sharp.Step16.CountPlacement
