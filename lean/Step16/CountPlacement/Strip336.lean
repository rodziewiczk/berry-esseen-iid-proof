module

public import Step16.Cover.Strip336

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip336Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 0 (by decide +kernel)⟩

def strip336Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 1 (by decide +kernel)⟩

def strip336Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 2 (by decide +kernel)⟩

def strip336Box0 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(-24587/20000), (23537/25000)⟩, (7737/100000), (18903/20000), (271/800), (47567/100000), (7737/100000), (7623/100000), (741969765191/700000000000), ⟨(979795897/2000000000), (2475238893/5000000000)⟩, ⟨(-60858698662191/100000000000000), (58259697824541/125000000000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell0, strip336Cell1, strip336Cell2]⟩]⟩

theorem strip336Box0_checked : strip336Box0.check 16 = true := by decide +kernel

def strip336Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip336Box0, strip336Box0_checked⟩]

end Sharp.Step16.CountPlacement
