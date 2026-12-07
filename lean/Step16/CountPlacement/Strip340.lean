module

public import Step16.Cover.Strip340

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip340Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 0 (by decide +kernel)⟩

def strip340Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(17/42), (341/840)⟩, ⟨0, (1/2)⟩, strip340From0.certified 1 (by decide +kernel)⟩

def strip340Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 2 (by decide +kernel)⟩

def strip340Box0 : CountCover :=
  ⟨⟨⟨(17/42), (341/840)⟩, ⟨(-59573/50000), (22907/25000)⟩, (1801/25000), (94839/100000), (16733/50000), (2323/5000), (7203/100000), (1801/25000), (4427624827181/4200000000000), ⟨(2454229539/5000000000), (4956385229/10000000000)⟩, ⟨(-295266737247217/500000000000000), (113535916440703/250000000000000)⟩⟩,
   [⟨⟨(17/42), (341/840)⟩, [strip340Cell0, strip340Cell1, strip340Cell2]⟩]⟩

theorem strip340Box0_checked : strip340Box0.check 16 = true := by decide +kernel

def strip340Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip340Box0, strip340Box0_checked⟩]

end Sharp.Step16.CountPlacement
