module

public import Eighteen.Cover.Strip366

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip366Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(61/140), (367/840)⟩, ⟨0, (1/2)⟩, strip366From0.certified 0 (by decide +kernel)⟩

def strip366Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 1 (by decide +kernel)⟩

def strip366Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(61/140), (367/840)⟩, ⟨0, (1/2)⟩, strip366From0.certified 2 (by decide +kernel)⟩

def strip366Box0 : CountCover :=
  ⟨⟨⟨(61/140), (367/840)⟩, ⟨(-92553/100000), (14759/20000)⟩, (1047/25000), (97327/100000), (15273/50000), (37953/100000), (3917/100000), (1047/25000), (1228932896039/1200000000000), ⟨(2479250627/5000000000), (4983429117/10000000000)⟩, ⟨(-461231315065701/1000000000000000), (73550430337803/200000000000000)⟩⟩,
   [⟨⟨(61/140), (367/840)⟩, [strip366Cell0, strip366Cell1, strip366Cell2]⟩]⟩

theorem strip366Box0_checked : strip366Box0.check 18 = true := by decide +kernel

def strip366Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip366Box0, strip366Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
