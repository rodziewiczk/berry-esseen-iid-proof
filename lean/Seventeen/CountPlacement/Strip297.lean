module

public import Seventeen.Cover.Strip297

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip297Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(99/280), (149/420)⟩, ⟨(1/4), (1/2)⟩, strip297From0.certified 0 (by decide +kernel)⟩

def strip297Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 1 (by decide +kernel)⟩

def strip297Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(99/280), (149/420)⟩, ⟨0, (1/4)⟩, strip297From0.certified 2 (by decide +kernel)⟩

def strip297Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(99/280), (149/420)⟩, ⟨(1/4), (1/2)⟩, strip297From0.certified 3 (by decide +kernel)⟩

def strip297Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 4 (by decide +kernel)⟩

def strip297Box0 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-31203/20000), (14627/12500)⟩, (2607/20000), (46047/50000), (19101/50000), (2313/4000), (2607/20000), (10961/100000), (297475283369/262500000000), ⟨(4780781039/10000000000), (2431941317/5000000000)⟩, ⟨(-75883864914351/100000000000000), (35572005643759/62500000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell0, strip297Cell1, strip297Cell2, strip297Cell3, strip297Cell4]⟩]⟩

theorem strip297Box0_checked : strip297Box0.check 17 = true := by decide +kernel

def strip297Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip297Box0, strip297Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
