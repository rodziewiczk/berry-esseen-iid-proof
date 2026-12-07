module

public import Seventeen.Cover.Strip407

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip407Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(407/840), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 0 (by decide +kernel)⟩

def strip407Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(407/840), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 1 (by decide +kernel)⟩

def strip407Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(8237783492445071/17000000000000000), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 2 (by decide +kernel)⟩

def strip407Box0 : CountCover :=
  ⟨⟨⟨(407/840), (17/35)⟩, ⟨(-11401/20000), (52447/100000)⟩, (287/100000), (99789/100000), (29663/100000), (26121/100000), (269/100000), (287/100000), (35042877563/35000000000), ⟨(4997604301/10000000000), (4999647407/10000000000)⟩, ⟨(-57000980087207/200000000000000), (262216507554929/1000000000000000)⟩⟩,
   [⟨⟨(407/840), (8237783492445071/17000000000000000)⟩, [strip407Cell0, strip407Cell1]⟩,
    ⟨⟨(8237783492445071/17000000000000000), (17/35)⟩, [strip407Cell0, strip407Cell1, strip407Cell2]⟩]⟩

theorem strip407Box0_checked : strip407Box0.check 17 = true := by decide +kernel

def strip407Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip407Box0, strip407Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
