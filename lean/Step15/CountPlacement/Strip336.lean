module

public import Step15.Cover.Strip336

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip336Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 0 (by decide +kernel)⟩

def strip336Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 1 (by decide +kernel)⟩

def strip336Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 2 (by decide +kernel)⟩

def strip336Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 3 (by decide +kernel)⟩

def strip336Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 4 (by decide +kernel)⟩

def strip336Box0 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(-113751/100000), (-15209/20000)⟩, (891/20000), (48297/50000), (15849/50000), (45083/100000), (891/20000), (4411/100000), (741969765191/700000000000), ⟨(979795897/2000000000), (493159891/1000000000)⟩, ⟨(-56097430761141/100000000000000), (-14901715797473/40000000000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell0, strip336Cell1]⟩]⟩

theorem strip336Box0_checked : strip336Box0.check 15 = true := by decide +kernel

def strip336Box1 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(-38023/50000), (40899/100000)⟩, (8699/100000), (46757/50000), (17651/50000), (49617/100000), (8699/100000), (8591/100000), (741969765191/700000000000), ⟨(979795897/2000000000), (1240050431/2500000000)⟩, ⟨(-47150437537913/125000000000000), (50716822577469/250000000000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell2, strip336Cell3]⟩]⟩

theorem strip336Box1_checked : strip336Box1.check 15 = true := by decide +kernel

def strip336Box2 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(20449/50000), (43779/50000)⟩, (981/20000), (96237/100000), (6347/20000), (45331/100000), (981/20000), (152/3125), (741969765191/700000000000), ⟨(979795897/2000000000), (2467319791/5000000000)⟩, ⟨(20035846297753/100000000000000), (108016793130189/250000000000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell4]⟩]⟩

theorem strip336Box2_checked : strip336Box2.check 15 = true := by decide +kernel

def strip336Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip336Box0, strip336Box0_checked⟩,
   ⟨strip336Box1, strip336Box1_checked⟩,
   ⟨strip336Box2, strip336Box2_checked⟩]

end Sharp.Step15.CountPlacement
