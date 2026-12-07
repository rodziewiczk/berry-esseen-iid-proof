module

public import Step15.Cover.Strip403

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip403Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(403/840), (101/210)⟩, ⟨(-1/2), 0⟩, strip403From0.certified 0 (by decide +kernel)⟩

def strip403Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(403/840), (101/210)⟩, ⟨0, (1/2)⟩, strip403From0.certified 1 (by decide +kernel)⟩

def strip403Box0 : CountCover :=
  ⟨⟨⟨(403/840), (101/210)⟩, ⟨(-63029/100000), (56731/100000)⟩, (183/20000), (49631/50000), (15129/50000), (28219/100000), (843/100000), (183/20000), (70152510097/70000000000), ⟨(1248975629/2500000000), (625308909/1250000000)⟩, ⟨(-39412595225361/125000000000000), (35474399716479/125000000000000)⟩⟩,
   [⟨⟨(403/840), (101/210)⟩, [strip403Cell0, strip403Cell1]⟩]⟩

theorem strip403Box0_checked : strip403Box0.check 15 = true := by decide +kernel

def strip403Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip403Box0, strip403Box0_checked⟩]

end Sharp.Step15.CountPlacement
