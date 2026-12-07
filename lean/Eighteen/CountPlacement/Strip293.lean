module

public import Eighteen.Cover.Strip293

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip293Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 0 (by decide +kernel)⟩

def strip293Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(293/840), (7/20)⟩, ⟨0, (1/4)⟩, strip293From0.certified 1 (by decide +kernel)⟩

def strip293Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(293/840), (7/20)⟩, ⟨(1/4), (1/2)⟩, strip293From0.certified 2 (by decide +kernel)⟩

def strip293Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 3 (by decide +kernel)⟩

def strip293Box0 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-37657/25000), (56271/50000)⟩, (11959/100000), (11643/12500), (36459/100000), (7059/12500), (11959/100000), (9943/100000), (142828809/125000000), ⟨(4765935793/10000000000), (4838841689/10000000000)⟩, ⟨(-182216261482673/250000000000000), (272286460681719/500000000000000)⟩⟩,
   [⟨⟨(293/840), (7/20)⟩, [strip293Cell0, strip293Cell1, strip293Cell2, strip293Cell3]⟩]⟩

theorem strip293Box0_checked : strip293Box0.check 18 = true := by decide +kernel

def strip293Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip293Box0, strip293Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
