module

public import Seventeen.Cover.Strip302

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip302Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(151/420), (101/280)⟩, ⟨(1/4), (1/2)⟩, strip302From0.certified 0 (by decide +kernel)⟩

def strip302Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 1 (by decide +kernel)⟩

def strip302Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(151/420), (101/280)⟩, ⟨0, (1/4)⟩, strip302From0.certified 2 (by decide +kernel)⟩

def strip302Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(151/420), (101/280)⟩, ⟨(1/4), (1/2)⟩, strip302From0.certified 3 (by decide +kernel)⟩

def strip302Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 4 (by decide +kernel)⟩

def strip302Box0 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-18759/12500), (112571/100000)⟩, (5999/50000), (46307/50000), (37107/100000), (55933/100000), (5999/50000), (10327/100000), (448806594761/400000000000), ⟨(4798608547/10000000000), (609376137/1250000000)⟩, ⟨(-11431286953983/15625000000000), (68598081118227/125000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell0, strip302Cell1, strip302Cell2, strip302Cell3, strip302Cell4]⟩]⟩

theorem strip302Box0_checked : strip302Box0.check 17 = true := by decide +kernel

def strip302Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip302Box0, strip302Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
