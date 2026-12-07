module

public import Eighteen.Cover.Strip406

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip406Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(29/60), (407/840)⟩, ⟨0, (1/2)⟩, strip406From0.certified 0 (by decide +kernel)⟩

def strip406Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(29/60), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 1 (by decide +kernel)⟩

def strip406Box0 : CountCover :=
  ⟨⟨⟨(29/60), (407/840)⟩, ⟨(-1431/2500), (26181/50000)⟩, (137/50000), (99809/100000), (29483/100000), (26119/100000), (129/50000), (137/50000), (8412078179363/8400000000000), ⟨(99944429/200000000), (2499563511/5000000000)⟩, ⟨(-3576875384241/12500000000000), (65441072281491/250000000000000)⟩⟩,
   [⟨⟨(29/60), (407/840)⟩, [strip406Cell0, strip406Cell1]⟩]⟩

theorem strip406Box0_checked : strip406Box0.check 18 = true := by decide +kernel

def strip406Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip406Box0, strip406Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
