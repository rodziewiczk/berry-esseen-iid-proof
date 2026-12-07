module

public import Eighteen.Cover.Strip277

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip277Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(277/840), (139/420)⟩, ⟨(1/8), (1/4)⟩, strip277From0.certified 0 (by decide +kernel)⟩

def strip277Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(277/840), (139/420)⟩, ⟨(1/4), (1/2)⟩, strip277From0.certified 1 (by decide +kernel)⟩

def strip277Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 2 (by decide +kernel)⟩

def strip277Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(277/840), (139/420)⟩, ⟨0, (1/4)⟩, strip277From0.certified 3 (by decide +kernel)⟩

def strip277Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(277/840), (139/420)⟩, ⟨(1/4), (1/2)⟩, strip277From0.certified 4 (by decide +kernel)⟩

def strip277Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 5 (by decide +kernel)⟩

def strip277Box0 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-82741/50000), (12383/10000)⟩, (729/5000), (11501/12500), (39419/100000), (12309/20000), (729/5000), (11207/100000), (20720593169/17500000000), ⟨(470126569/1000000000), (598856857/1250000000)⟩, ⟨(-49550015205037/62500000000000), (7415644460231/12500000000000)⟩⟩,
   [⟨⟨(277/840), (139/420)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell4, strip277Cell5]⟩]⟩

theorem strip277Box0_checked : strip277Box0.check 18 = true := by decide +kernel

def strip277Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip277Box0, strip277Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
