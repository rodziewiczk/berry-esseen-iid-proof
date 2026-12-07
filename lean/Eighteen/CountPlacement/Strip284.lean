module

public import Eighteen.Cover.Strip284

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip284Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(71/210), (19/56)⟩, ⟨(1/4), (1/2)⟩, strip284From0.certified 0 (by decide +kernel)⟩

def strip284Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From0.certified 1 (by decide +kernel)⟩

def strip284Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(71/210), (19/56)⟩, ⟨0, (1/4)⟩, strip284From0.certified 2 (by decide +kernel)⟩

def strip284Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(71/210), (19/56)⟩, ⟨(1/4), (1/2)⟩, strip284From0.certified 3 (by decide +kernel)⟩

def strip284Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From0.certified 4 (by decide +kernel)⟩

def strip284Box0 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-158603/100000), (4741/4000)⟩, (833/6250), (23137/25000), (759/2000), (1851/3125), (833/6250), (2653/25000), (46605846979/40000000000), ⟨(2365305731/5000000000), (1203056947/2500000000)⟩, ⟨(-190808440965041/250000000000000), (5703692985727/10000000000000)⟩⟩,
   [⟨⟨(71/210), (19/56)⟩, [strip284Cell0, strip284Cell1, strip284Cell2, strip284Cell3, strip284Cell4]⟩]⟩

theorem strip284Box0_checked : strip284Box0.check 18 = true := by decide +kernel

def strip284Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip284Box0, strip284Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
