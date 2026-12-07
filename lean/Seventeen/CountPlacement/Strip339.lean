module

public import Seventeen.Cover.Strip339

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip339Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(113/280), (17/42)⟩, ⟨0, (1/2)⟩, strip339From0.certified 0 (by decide +kernel)⟩

def strip339Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(113/280), (17/42)⟩, ⟨(-1/2), 0⟩, strip339From0.certified 1 (by decide +kernel)⟩

def strip339Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(113/280), (17/42)⟩, ⟨0, (1/2)⟩, strip339From0.certified 2 (by decide +kernel)⟩

def strip339Box0 : CountCover :=
  ⟨⟨⟨(113/280), (17/42)⟩, ⟨(-58333/50000), (89499/100000)⟩, (3451/50000), (47663/50000), (204/625), (45667/100000), (3451/50000), (3441/50000), (221677561271/210000000000), ⟨(4906134227/10000000000), (197985739/400000000)⟩, ⟨(-11549102113087/20000000000000), (17719525654761/40000000000000)⟩⟩,
   [⟨⟨(113/280), (17/42)⟩, [strip339Cell0, strip339Cell1, strip339Cell2]⟩]⟩

theorem strip339Box0_checked : strip339Box0.check 17 = true := by decide +kernel

def strip339Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip339Box0, strip339Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
