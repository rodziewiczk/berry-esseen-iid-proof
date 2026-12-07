module

public import Step16.Cover.Strip408

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip408Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(17/35), (3892304192023749/8000000000000000)⟩, ⟨0, (1/2)⟩, strip408From0.certified 0 (by decide +kernel)⟩

def strip408Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(17/35), (409/840)⟩, ⟨(-1/2), 0⟩, strip408From0.certified 1 (by decide +kernel)⟩

def strip408Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(17/35), (409/840)⟩, ⟨0, (1/2)⟩, strip408From0.certified 2 (by decide +kernel)⟩

def strip408Box0 : CountCover :=
  ⟨⟨⟨(17/35), (409/840)⟩, ⟨(-56919/100000), (2107/4000)⟩, (39/12500), (99757/100000), (2987/10000), (3271/12500), (73/25000), (39/12500), (2102161579187/2100000000000), ⟨(4997958767/10000000000), (2500117571/5000000000)⟩, ⟨(-142304192023749/500000000000000), (5267747722097/20000000000000)⟩⟩,
   [⟨⟨(17/35), (3892304192023749/8000000000000000)⟩, [strip408Cell0, strip408Cell1, strip408Cell2]⟩,
    ⟨⟨(3892304192023749/8000000000000000), (409/840)⟩, [strip408Cell1, strip408Cell2]⟩]⟩

theorem strip408Box0_checked : strip408Box0.check 16 = true := by decide +kernel

def strip408Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip408Box0, strip408Box0_checked⟩]

end Sharp.Step16.CountPlacement
