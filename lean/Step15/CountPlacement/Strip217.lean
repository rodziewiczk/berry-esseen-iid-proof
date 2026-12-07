module

public import Step15.Cover.Strip217

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip217Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(31/120), (29/112)⟩, ⟨0, (1/16)⟩, strip217From0.certified 0 (by decide +kernel)⟩

def strip217Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(29/112), (109/420)⟩, ⟨0, (1/16)⟩, strip217From0.certified 1 (by decide +kernel)⟩

def strip217Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(31/120), (109/420)⟩, ⟨(1/16), (1/8)⟩, strip217From0.certified 2 (by decide +kernel)⟩

def strip217Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(31/120), (109/420)⟩, ⟨(1/8), (3/16)⟩, strip217From0.certified 3 (by decide +kernel)⟩

def strip217Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(31/120), (29/112)⟩, ⟨(3/16), (1/4)⟩, strip217From0.certified 4 (by decide +kernel)⟩

def strip217Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(29/112), (109/420)⟩, ⟨(3/16), (1/4)⟩, strip217From0.certified 5 (by decide +kernel)⟩

def strip217Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(31/120), (29/112)⟩, ⟨(1/4), (5/16)⟩, strip217From0.certified 6 (by decide +kernel)⟩

def strip217Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(29/112), (109/420)⟩, ⟨(1/4), (5/16)⟩, strip217From0.certified 7 (by decide +kernel)⟩

def strip217Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(31/120), (109/420)⟩, ⟨(-11/16), (-5/8)⟩, strip217From0.certified 8 (by decide +kernel)⟩

def strip217Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(31/120), (109/420)⟩, ⟨(-5/8), (-1/2)⟩, strip217From0.certified 9 (by decide +kernel)⟩

def strip217Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(31/120), (109/420)⟩, ⟨(-1/2), 0⟩, strip217From0.certified 10 (by decide +kernel)⟩

def strip217Box0 : CountCover :=
  ⟨⟨⟨(31/120), (109/420)⟩, ⟨(37753/100000), (15627/10000)⟩, (1171/4000), (82009/100000), (32681/50000), (93203/100000), (1171/4000), (17997/100000), (47344228853984787174513967234550751730564172138723/35062469480121704669746579585283507097850000000000), ⟨(875436399/2000000000), (2300477497/5000000000)⟩, ⟨(33050350371447/200000000000000), (35949561845619/50000000000000)⟩⟩,
   [⟨⟨(31/120), (29/112)⟩, [strip217Cell0, strip217Cell2, strip217Cell3, strip217Cell4, strip217Cell6, strip217Cell8, strip217Cell9, strip217Cell10]⟩,
    ⟨⟨(29/112), (109/420)⟩, [strip217Cell1, strip217Cell2, strip217Cell3, strip217Cell5, strip217Cell7, strip217Cell8, strip217Cell9, strip217Cell10]⟩]⟩

theorem strip217Box0_checked : strip217Box0.check 15 = true := by decide +kernel

def strip217Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip217Box0, strip217Box0_checked⟩]

end Sharp.Step15.CountPlacement
