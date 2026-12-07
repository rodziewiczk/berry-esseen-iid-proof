module

public import Step16.Cover.Strip379

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip379Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 0 (by decide +kernel)⟩

def strip379Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 1 (by decide +kernel)⟩

def strip379Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 2 (by decide +kernel)⟩

def strip379Box0 : CountCover :=
  ⟨⟨⟨(379/840), (19/42)⟩, ⟨(-21031/25000), (69291/100000)⟩, (1599/50000), (97709/100000), (30797/100000), (35387/100000), (2927/100000), (1599/50000), (141914912387/140000000000), ⟨(2488059637/5000000000), (15616597/31250000)⟩, ⟨(-328432651507/781250000000), (1082089622727/3125000000000)⟩⟩,
   [⟨⟨(379/840), (19/42)⟩, [strip379Cell0, strip379Cell1, strip379Cell2]⟩]⟩

theorem strip379Box0_checked : strip379Box0.check 16 = true := by decide +kernel

def strip379Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip379Box0, strip379Box0_checked⟩]

end Sharp.Step16.CountPlacement
