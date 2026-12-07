module

public import Seventeen.Cover.Strip374

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip374Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(187/420), (25/56)⟩, ⟨0, (1/2)⟩, strip374From0.certified 0 (by decide +kernel)⟩

def strip374Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(187/420), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 1 (by decide +kernel)⟩

def strip374Box0 : CountCover :=
  ⟨⟨⟨(187/420), (25/56)⟩, ⟨(-87109/100000), (70769/100000)⟩, (3553/100000), (48801/50000), (15303/50000), (1451/4000), (3277/100000), (3553/100000), (284854009/280000000), ⟨(2484960431/5000000000), (4992194929/10000000000)⟩, ⟨(-434865108070261/1000000000000000), (353292642930401/1000000000000000)⟩⟩,
   [⟨⟨(187/420), (25/56)⟩, [strip374Cell0, strip374Cell1]⟩]⟩

theorem strip374Box0_checked : strip374Box0.check 17 = true := by decide +kernel

def strip374Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip374Box0, strip374Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
