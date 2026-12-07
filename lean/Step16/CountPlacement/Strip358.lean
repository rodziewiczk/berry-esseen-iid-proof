module

public import Step16.Cover.Strip358

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip358Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 0 (by decide +kernel)⟩

def strip358Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 1 (by decide +kernel)⟩

def strip358Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 2 (by decide +kernel)⟩

def strip358Box0 : CountCover :=
  ⟨⟨⟨(179/420), (359/840)⟩, ⟨(-25719/25000), (40543/50000)⟩, (671/12500), (48099/50000), (32013/100000), (20753/50000), (5089/100000), (671/12500), (288970379217/280000000000), ⟨(4945221473/10000000000), (498077779/1000000000)⟩, ⟨(-12810062398101/25000000000000), (20193567393997/50000000000000)⟩⟩,
   [⟨⟨(179/420), (359/840)⟩, [strip358Cell0, strip358Cell1, strip358Cell2]⟩]⟩

theorem strip358Box0_checked : strip358Box0.check 16 = true := by decide +kernel

def strip358Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip358Box0, strip358Box0_checked⟩]

end Sharp.Step16.CountPlacement
