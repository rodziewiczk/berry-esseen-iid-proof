module

public import Seventeen.Cover.Strip408

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip408Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(17/35), (409/840)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 0 (by decide +kernel)⟩

def strip408Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(17/35), (409/840)⟩, ⟨0, (1/2)⟩, strip408From0.certified 1 (by decide +kernel)⟩

def strip408Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(17/35), (409/840)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 2 (by decide +kernel)⟩

def strip408Box0 : CountCover :=
  ⟨⟨⟨(17/35), (409/840)⟩, ⟨(-2801/5000), (51851/100000)⟩, (97/50000), (6241/6250), (7413/25000), (806/3125), (183/100000), (97/50000), (2102161579187/2100000000000), ⟨(4997958767/10000000000), (4999426291/10000000000)⟩, ⟨(-14003393041091/50000000000000), (259225252614641/1000000000000000)⟩⟩,
   [⟨⟨(17/35), (409/840)⟩, [strip408Cell0, strip408Cell1, strip408Cell2]⟩]⟩

theorem strip408Box0_checked : strip408Box0.check 17 = true := by decide +kernel

def strip408Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip408Box0, strip408Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
