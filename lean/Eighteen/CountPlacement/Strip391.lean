module

public import Eighteen.Cover.Strip391

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip391Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(391/840), (7/15)⟩, ⟨0, (1/2)⟩, strip391From0.certified 0 (by decide +kernel)⟩

def strip391Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(391/840), (7/15)⟩, ⟨(-1/2), 0⟩, strip391From0.certified 1 (by decide +kernel)⟩

def strip391Box0 : CountCover :=
  ⟨⟨⟨(391/840), (7/15)⟩, ⟨(-71143/100000), (30371/50000)⟩, (1733/100000), (12357/12500), (14881/50000), (1923/6250), (1593/100000), (1733/100000), (15100260167/15000000000), ⟨(199522673/400000000), (4998516447/10000000000)⟩, ⟨(-355609455588921/1000000000000000), (151809943011837/500000000000000)⟩⟩,
   [⟨⟨(391/840), (7/15)⟩, [strip391Cell0, strip391Cell1]⟩]⟩

theorem strip391Box0_checked : strip391Box0.check 18 = true := by decide +kernel

def strip391Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip391Box0, strip391Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
