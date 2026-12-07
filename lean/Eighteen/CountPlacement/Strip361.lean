module

public import Eighteen.Cover.Strip361

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip361Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 0 (by decide +kernel)⟩

def strip361Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 1 (by decide +kernel)⟩

def strip361Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 2 (by decide +kernel)⟩

def strip361Box0 : CountCover :=
  ⟨⟨⟨(361/840), (181/420)⟩, ⟨(-19329/20000), (15267/20000)⟩, (4657/100000), (12129/12500), (961/3125), (9823/25000), (2199/50000), (4657/100000), (617357103431/600000000000), ⟨(1237605071/2500000000), (2489074369/5000000000)⟩, ⟨(-48111318478401/100000000000000), (38000698391523/100000000000000)⟩⟩,
   [⟨⟨(361/840), (181/420)⟩, [strip361Cell0, strip361Cell1, strip361Cell2]⟩]⟩

theorem strip361Box0_checked : strip361Box0.check 18 = true := by decide +kernel

def strip361Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip361Box0, strip361Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
