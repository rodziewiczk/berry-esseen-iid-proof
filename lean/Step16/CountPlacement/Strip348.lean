module

public import Step16.Cover.Strip348

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip348Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 0 (by decide +kernel)⟩

def strip348Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 1 (by decide +kernel)⟩

def strip348Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 2 (by decide +kernel)⟩

def strip348Box0 : CountCover :=
  ⟨⟨⟨(29/70), (349/840)⟩, ⟨(-111811/100000), (43423/50000)⟩, (6387/100000), (2983/3125), (32769/100000), (44303/100000), (249/4000), (6387/100000), (876621195139/840000000000), ⟨(4925982757/10000000000), (4968375999/10000000000)⟩, ⟨(-555519088824189/1000000000000000), (215741791004577/500000000000000)⟩⟩,
   [⟨⟨(29/70), (349/840)⟩, [strip348Cell0, strip348Cell1, strip348Cell2]⟩]⟩

theorem strip348Box0_checked : strip348Box0.check 16 = true := by decide +kernel

def strip348Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip348Box0, strip348Box0_checked⟩]

end Sharp.Step16.CountPlacement
