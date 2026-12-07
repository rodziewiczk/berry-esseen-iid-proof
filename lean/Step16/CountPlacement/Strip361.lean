module

public import Step16.Cover.Strip361

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip361Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 0 (by decide +kernel)⟩

def strip361Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 1 (by decide +kernel)⟩

def strip361Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 2 (by decide +kernel)⟩

def strip361Box0 : CountCover :=
  ⟨⟨⟨(361/840), (181/420)⟩, ⟨(-50121/50000), (79397/100000)⟩, (5063/100000), (3013/3125), (15901/50000), (20343/50000), (4767/100000), (5063/100000), (617357103431/600000000000), ⟨(1237605071/2500000000), (1245985557/2500000000)⟩, ⟨(-62450042102397/125000000000000), (98927515269129/250000000000000)⟩⟩,
   [⟨⟨(361/840), (181/420)⟩, [strip361Cell0, strip361Cell1, strip361Cell2]⟩]⟩

theorem strip361Box0_checked : strip361Box0.check 16 = true := by decide +kernel

def strip361Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip361Box0, strip361Box0_checked⟩]

end Sharp.Step16.CountPlacement
