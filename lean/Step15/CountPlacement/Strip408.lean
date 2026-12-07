module

public import Step15.Cover.Strip408

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip408Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(17/35), (2430105756866219/5000000000000000)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 0 (by decide +kernel)⟩

def strip408Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(17/35), (409/840)⟩, ⟨0, (1/2)⟩, strip408From0.certified 1 (by decide +kernel)⟩

def strip408Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(17/35), (409/840)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 2 (by decide +kernel)⟩

def strip408Box0 : CountCover :=
  ⟨⟨⟨(17/35), (409/840)⟩, ⟨(-58049/100000), (26857/50000)⟩, (111/25000), (19927/20000), (30133/100000), (13301/50000), (413/100000), (111/25000), (2102161579187/2100000000000), ⟨(4997958767/10000000000), (5001244993/10000000000)⟩, ⟨(-290317270598657/1000000000000000), (134318436777001/500000000000000)⟩⟩,
   [⟨⟨(17/35), (2430105756866219/5000000000000000)⟩, [strip408Cell0, strip408Cell1, strip408Cell2]⟩,
    ⟨⟨(2430105756866219/5000000000000000), (409/840)⟩, [strip408Cell1, strip408Cell2]⟩]⟩

theorem strip408Box0_checked : strip408Box0.check 15 = true := by decide +kernel

def strip408Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip408Box0, strip408Box0_checked⟩]

end Sharp.Step15.CountPlacement
