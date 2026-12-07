module

public import Step16.Cover.Strip364

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip364Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 0 (by decide +kernel)⟩

def strip364Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 1 (by decide +kernel)⟩

def strip364Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 2 (by decide +kernel)⟩

def strip364Box0 : CountCover :=
  ⟨⟨⟨(13/30), (73/168)⟩, ⟨(-19513/20000), (38841/50000)⟩, (4747/100000), (19327/20000), (31599/100000), (39823/100000), (1111/25000), (4747/100000), (861826241203/840000000000), ⟨(4955356249/10000000000), (2493389979/5000000000)⟩, ⟨(-48653518660227/100000000000000), (96845760174339/250000000000000)⟩⟩,
   [⟨⟨(13/30), (73/168)⟩, [strip364Cell0, strip364Cell1, strip364Cell2]⟩]⟩

theorem strip364Box0_checked : strip364Box0.check 16 = true := by decide +kernel

def strip364Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip364Box0, strip364Box0_checked⟩]

end Sharp.Step16.CountPlacement
