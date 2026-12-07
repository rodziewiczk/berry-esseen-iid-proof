module

public import Step16.Cover.Strip406

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip406Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(29/60), (407/840)⟩, ⟨0, (1/2)⟩, strip406From0.certified 0 (by decide +kernel)⟩

def strip406Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(29/60), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 1 (by decide +kernel)⟩

def strip406Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(29/60), (407/840)⟩, ⟨0, (1/2)⟩, strip406From0.certified 2 (by decide +kernel)⟩

def strip406Box0 : CountCover :=
  ⟨⟨⟨(29/60), (407/840)⟩, ⟨(-58901/100000), (3367/6250)⟩, (497/100000), (3113/3125), (29911/100000), (6701/25000), (463/100000), (497/100000), (8412078179363/8400000000000), ⟨(99944429/200000000), (200028443/400000000)⟩, ⟨(-11781875321143/40000000000000), (673495767581/2500000000000)⟩⟩,
   [⟨⟨(29/60), (407/840)⟩, [strip406Cell0, strip406Cell1, strip406Cell2]⟩]⟩

theorem strip406Box0_checked : strip406Box0.check 16 = true := by decide +kernel

def strip406Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip406Box0, strip406Box0_checked⟩]

end Sharp.Step16.CountPlacement
