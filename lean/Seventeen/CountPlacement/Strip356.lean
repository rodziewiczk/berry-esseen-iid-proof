module

public import Seventeen.Cover.Strip356

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip356Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 0 (by decide +kernel)⟩

def strip356Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 1 (by decide +kernel)⟩

def strip356Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 2 (by decide +kernel)⟩

def strip356Box0 : CountCover :=
  ⟨⟨⟨(89/210), (17/40)⟩, ⟨(-51211/50000), (80337/100000)⟩, (531/10000), (96433/100000), (7873/25000), (8249/20000), (5069/100000), (531/10000), (51710047649/50000000000), ⟨(1235402291/2500000000), (2487461203/5000000000)⟩, ⟨(-127385375666833/250000000000000), (199835170665411/500000000000000)⟩⟩,
   [⟨⟨(89/210), (17/40)⟩, [strip356Cell0, strip356Cell1, strip356Cell2]⟩]⟩

theorem strip356Box0_checked : strip356Box0.check 17 = true := by decide +kernel

def strip356Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip356Box0, strip356Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
