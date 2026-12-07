module

public import Seventeen.Cover.Strip299

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip299Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(299/840), (5/14)⟩, ⟨(1/4), (1/2)⟩, strip299From0.certified 0 (by decide +kernel)⟩

def strip299Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 1 (by decide +kernel)⟩

def strip299Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(299/840), (5/14)⟩, ⟨0, (1/4)⟩, strip299From0.certified 2 (by decide +kernel)⟩

def strip299Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(299/840), (5/14)⟩, ⟨(1/4), (1/2)⟩, strip299From0.certified 3 (by decide +kernel)⟩

def strip299Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 4 (by decide +kernel)⟩

def strip299Box0 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-76737/50000), (57547/50000)⟩, (1259/10000), (92319/100000), (9439/25000), (7129/12500), (1259/10000), (267/2500), (5643409657/5000000000), ⟨(4788008807/10000000000), (19016567/39062500)⟩, ⟨(-1459274301879/1953125000000), (1094346381149/1953125000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell0, strip299Cell1, strip299Cell2, strip299Cell3, strip299Cell4]⟩]⟩

theorem strip299Box0_checked : strip299Box0.check 17 = true := by decide +kernel

def strip299Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip299Box0, strip299Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
