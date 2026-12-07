module

public import Eighteen.Cover.Strip364

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip364Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 0 (by decide +kernel)⟩

def strip364Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 1 (by decide +kernel)⟩

def strip364Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 2 (by decide +kernel)⟩

def strip364Box0 : CountCover :=
  ⟨⟨⟨(13/30), (73/168)⟩, ⟨(-23549/25000), (74811/100000)⟩, (547/12500), (97209/100000), (6127/20000), (481/1250), (411/10000), (547/12500), (861826241203/840000000000), ⟨(4955356249/10000000000), (249070261/500000000)⟩, ⟨(-5865355576289/12500000000000), (18633195295671/50000000000000)⟩⟩,
   [⟨⟨(13/30), (73/168)⟩, [strip364Cell0, strip364Cell1, strip364Cell2]⟩]⟩

theorem strip364Box0_checked : strip364Box0.check 18 = true := by decide +kernel

def strip364Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip364Box0, strip364Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
