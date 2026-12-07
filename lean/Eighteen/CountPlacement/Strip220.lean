module

public import Eighteen.Cover.Strip220

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip220Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/42), (21/80)⟩, ⟨(-21/32), (-5/8)⟩, strip220From0.certified 0 (by decide +kernel)⟩

def strip220Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(21/80), (221/840)⟩, ⟨(-21/32), (-5/8)⟩, strip220From0.certified 1 (by decide +kernel)⟩

def strip220Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(11/42), (221/840)⟩, ⟨(-5/8), (-1/2)⟩, strip220From0.certified 2 (by decide +kernel)⟩

def strip220Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/42), (221/840)⟩, ⟨(-1/2), (-3/8)⟩, strip220From0.certified 3 (by decide +kernel)⟩

def strip220Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/42), (21/80)⟩, ⟨(-3/8), (-5/16)⟩, strip220From0.certified 4 (by decide +kernel)⟩

def strip220Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(21/80), (221/840)⟩, ⟨(-3/8), (-5/16)⟩, strip220From0.certified 5 (by decide +kernel)⟩

def strip220Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/42), (21/80)⟩, ⟨(-5/16), (-1/4)⟩, strip220From0.certified 6 (by decide +kernel)⟩

def strip220Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(21/80), (221/840)⟩, ⟨(-5/16), (-1/4)⟩, strip220From0.certified 7 (by decide +kernel)⟩

def strip220Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/42), (221/840)⟩, ⟨(-1/4), 0⟩, strip220From0.certified 8 (by decide +kernel)⟩

def strip220Box0 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(-39729/50000), (7499/25000)⟩, (3299/12500), (87167/100000), (55553/100000), (4011/5000), (3299/12500), (15123/100000), (4053518130079363668090614021377136517754484386501/3005655314493108096932922939734827523675000000000), ⟨(1099177697/2500000000), (913320001/2000000000)⟩, ⟨(-36285290319729/100000000000000), (6848986687499/50000000000000)⟩⟩,
   [⟨⟨(11/42), (21/80)⟩, [strip220Cell0, strip220Cell2, strip220Cell3, strip220Cell4, strip220Cell6, strip220Cell8]⟩,
    ⟨⟨(21/80), (221/840)⟩, [strip220Cell1, strip220Cell2, strip220Cell3, strip220Cell5, strip220Cell7, strip220Cell8]⟩]⟩

theorem strip220Box0_checked : strip220Box0.check 18 = true := by decide +kernel

def strip220Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip220Box0, strip220Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
