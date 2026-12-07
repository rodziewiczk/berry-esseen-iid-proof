module

public import Eighteen.Cover.Strip356

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip356Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 0 (by decide +kernel)⟩

def strip356Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 1 (by decide +kernel)⟩

def strip356Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 2 (by decide +kernel)⟩

def strip356Box0 : CountCover :=
  ⟨⟨⟨(89/210), (17/40)⟩, ⟨(-50331/50000), (78853/100000)⟩, (5109/100000), (4837/5000), (7743/25000), (1623/4000), (4881/100000), (5109/100000), (51710047649/50000000000), ⟨(1235402291/2500000000), (4972055243/10000000000)⟩, ⟨(-250248512435433/500000000000000), (392061472076279/1000000000000000)⟩⟩,
   [⟨⟨(89/210), (17/40)⟩, [strip356Cell0, strip356Cell1, strip356Cell2]⟩]⟩

theorem strip356Box0_checked : strip356Box0.check 18 = true := by decide +kernel

def strip356Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip356Box0, strip356Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
