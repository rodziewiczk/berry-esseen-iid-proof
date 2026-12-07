module

public import Step16.Cover.Strip326

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip326Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 0 (by decide +kernel)⟩

def strip326Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 1 (by decide +kernel)⟩

def strip326Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 2 (by decide +kernel)⟩

def strip326Box0 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-134167/100000), (101961/100000)⟩, (4687/50000), (2339/2500), (17731/50000), (12683/25000), (4687/50000), (111/1250), (430293597941/400000000000), ⟨(2436582259/5000000000), (987119237/2000000000)⟩, ⟨(-132438826670579/200000000000000), (100647664523757/200000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell0, strip326Cell1, strip326Cell2]⟩]⟩

theorem strip326Box0_checked : strip326Box0.check 16 = true := by decide +kernel

def strip326Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip326Box0, strip326Box0_checked⟩]

end Sharp.Step16.CountPlacement
