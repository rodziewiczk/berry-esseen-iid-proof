module

public import Seventeen.Cover.Strip342

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip342Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 0 (by decide +kernel)⟩

def strip342Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 1 (by decide +kernel)⟩

def strip342Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 2 (by decide +kernel)⟩

def strip342Box0 : CountCover :=
  ⟨⟨⟨(57/140), (49/120)⟩, ⟨(-11417/10000), (21973/25000)⟩, (331/5000), (597/625), (16199/50000), (44881/100000), (657/10000), (331/5000), (1261718442821/1200000000000), ⟨(4913018939/10000000000), (990941653/2000000000)⟩, ⟨(-11313580852301/20000000000000), (21773960941369/50000000000000)⟩⟩,
   [⟨⟨(57/140), (49/120)⟩, [strip342Cell0, strip342Cell1, strip342Cell2]⟩]⟩

theorem strip342Box0_checked : strip342Box0.check 17 = true := by decide +kernel

def strip342Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip342Box0, strip342Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
