module

public import Eighteen.Cover.Strip272

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip272Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/8)⟩, strip272From0.certified 0 (by decide +kernel)⟩

def strip272Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(34/105), (109/336)⟩, ⟨(1/8), (3/16)⟩, strip272From0.certified 1 (by decide +kernel)⟩

def strip272Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(109/336), (13/40)⟩, ⟨(1/8), (3/16)⟩, strip272From0.certified 2 (by decide +kernel)⟩

def strip272Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(34/105), (13/40)⟩, ⟨(-13/16), (-3/4)⟩, strip272From0.certified 3 (by decide +kernel)⟩

def strip272Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(34/105), (13/40)⟩, ⟨(-3/4), (-1/2)⟩, strip272From0.certified 4 (by decide +kernel)⟩

def strip272Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(34/105), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 5 (by decide +kernel)⟩

def strip272Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(34/105), (13/40)⟩, ⟨0, (1/4)⟩, strip272From0.certified 6 (by decide +kernel)⟩

def strip272Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(34/105), (13/40)⟩, ⟨(1/4), (1/2)⟩, strip272From0.certified 7 (by decide +kernel)⟩

def strip272Box0 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-171143/100000), (128283/100000)⟩, (3133/20000), (45769/50000), (10163/25000), (31719/50000), (3133/20000), (11717/100000), (239658470183/200000000000), ⟨(1169820809/2500000000), (1193937231/2500000000)⟩, ⟨(-204333999525033/250000000000000), (153161849804373/250000000000000)⟩⟩,
   [⟨⟨(34/105), (109/336)⟩, [strip272Cell0, strip272Cell1, strip272Cell3, strip272Cell4, strip272Cell5, strip272Cell6, strip272Cell7]⟩,
    ⟨⟨(109/336), (13/40)⟩, [strip272Cell0, strip272Cell2, strip272Cell3, strip272Cell4, strip272Cell5, strip272Cell6, strip272Cell7]⟩]⟩

theorem strip272Box0_checked : strip272Box0.check 18 = true := by decide +kernel

def strip272Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip272Box0, strip272Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
