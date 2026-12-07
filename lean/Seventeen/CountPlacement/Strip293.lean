module

public import Seventeen.Cover.Strip293

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip293Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(293/840), (7/20)⟩, ⟨0, (1/4)⟩, strip293From0.certified 0 (by decide +kernel)⟩

def strip293Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(293/840), (7/20)⟩, ⟨(1/4), (1/2)⟩, strip293From0.certified 1 (by decide +kernel)⟩

def strip293Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 2 (by decide +kernel)⟩

def strip293Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(293/840), (7/20)⟩, ⟨0, (1/4)⟩, strip293From0.certified 3 (by decide +kernel)⟩

def strip293Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(293/840), (7/20)⟩, ⟨(1/4), (1/2)⟩, strip293From0.certified 4 (by decide +kernel)⟩

def strip293Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 5 (by decide +kernel)⟩

def strip293Box0 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-161343/100000), (60531/50000)⟩, (14007/100000), (91609/100000), (39303/100000), (7437/12500), (14007/100000), (11543/100000), (142828809/125000000), ⟨(4765935793/10000000000), (2427650159/5000000000)⟩, ⟨(-391684359603537/500000000000000), (146948091774429/250000000000000)⟩⟩,
   [⟨⟨(293/840), (7/20)⟩, [strip293Cell0, strip293Cell1, strip293Cell2, strip293Cell3, strip293Cell4, strip293Cell5]⟩]⟩

theorem strip293Box0_checked : strip293Box0.check 17 = true := by decide +kernel

def strip293Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip293Box0, strip293Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
