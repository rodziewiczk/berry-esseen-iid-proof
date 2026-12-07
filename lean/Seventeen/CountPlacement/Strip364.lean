module

public import Seventeen.Cover.Strip364

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip364Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 0 (by decide +kernel)⟩

def strip364Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(13/30), (73/168)⟩, ⟨0, (1/2)⟩, strip364From0.certified 1 (by decide +kernel)⟩

def strip364Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(13/30), (73/168)⟩, ⟨(-1/2), 0⟩, strip364From0.certified 2 (by decide +kernel)⟩

def strip364Box0 : CountCover :=
  ⟨⟨⟨(13/30), (73/168)⟩, ⟨(-957/1000), (38043/50000)⟩, (4541/100000), (96951/100000), (31059/100000), (39101/100000), (133/3125), (4541/100000), (861826241203/840000000000), ⟨(4955356249/10000000000), (1245953563/2500000000)⟩, ⟨(-1192377559791/2500000000000), (47399811397209/125000000000000)⟩⟩,
   [⟨⟨(13/30), (73/168)⟩, [strip364Cell0, strip364Cell1, strip364Cell2]⟩]⟩

theorem strip364Box0_checked : strip364Box0.check 17 = true := by decide +kernel

def strip364Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip364Box0, strip364Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
