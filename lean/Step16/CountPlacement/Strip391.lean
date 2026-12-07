module

public import Step16.Cover.Strip391

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip391Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(391/840), (7/15)⟩, ⟨0, (1/2)⟩, strip391From0.certified 0 (by decide +kernel)⟩

def strip391Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(391/840), (7/15)⟩, ⟨(-1/2), 0⟩, strip391From0.certified 1 (by decide +kernel)⟩

def strip391Box0 : CountCover :=
  ⟨⟨⟨(391/840), (7/15)⟩, ⟨(-18301/25000), (62553/100000)⟩, (1967/100000), (98559/100000), (30333/100000), (1979/6250), (897/50000), (1967/100000), (15100260167/15000000000), ⟨(199522673/400000000), (2000473/4000000)⟩, ⟨(-36610656373/100000000000), (125135587569/400000000000)⟩⟩,
   [⟨⟨(391/840), (7/15)⟩, [strip391Cell0, strip391Cell1]⟩]⟩

theorem strip391Box0_checked : strip391Box0.check 16 = true := by decide +kernel

def strip391Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip391Box0, strip391Box0_checked⟩]

end Sharp.Step16.CountPlacement
