module

public import Step16.Cover.Strip347

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip347Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 0 (by decide +kernel)⟩

def strip347Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 1 (by decide +kernel)⟩

def strip347Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 2 (by decide +kernel)⟩

def strip347Box0 : CountCover :=
  ⟨⟨⟨(347/840), (29/70)⟩, ⟨(-112719/100000), (10929/12500)⟩, (6489/100000), (4769/5000), (32831/100000), (22287/50000), (6343/100000), (6489/100000), (731398650873/700000000000), ⟨(38467941/78125000), (620872227/1250000000)⟩, ⟨(-69984096555213/125000000000000), (6785512568883/15625000000000)⟩⟩,
   [⟨⟨(347/840), (29/70)⟩, [strip347Cell0, strip347Cell1, strip347Cell2]⟩]⟩

theorem strip347Box0_checked : strip347Box0.check 16 = true := by decide +kernel

def strip347Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip347Box0, strip347Box0_checked⟩]

end Sharp.Step16.CountPlacement
