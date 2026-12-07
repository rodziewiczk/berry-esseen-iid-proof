module

public import Eighteen.Cover.Strip269

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip269Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 0 (by decide +kernel)⟩

def strip269Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(269/840), (9/28)⟩, ⟨0, (1/16)⟩, strip269From0.certified 1 (by decide +kernel)⟩

def strip269Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(269/840), (77/240)⟩, ⟨(1/16), (1/8)⟩, strip269From0.certified 2 (by decide +kernel)⟩

def strip269Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(77/240), (9/28)⟩, ⟨(1/16), (1/8)⟩, strip269From0.certified 3 (by decide +kernel)⟩

def strip269Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(269/840), (77/240)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 4 (by decide +kernel)⟩

def strip269Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(77/240), (9/28)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 5 (by decide +kernel)⟩

def strip269Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(269/840), (77/240)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 6 (by decide +kernel)⟩

def strip269Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(77/240), (9/28)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 7 (by decide +kernel)⟩

def strip269Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(269/840), (9/28)⟩, ⟨(-3/4), (-1/2)⟩, strip269From0.certified 8 (by decide +kernel)⟩

def strip269Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 9 (by decide +kernel)⟩

def strip269Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(269/840), (9/28)⟩, ⟨0, (1/4)⟩, strip269From0.certified 10 (by decide +kernel)⟩

def strip269Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(269/840), (9/28)⟩, ⟨(1/4), (1/2)⟩, strip269From0.certified 11 (by decide +kernel)⟩

def strip269Box0 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-174863/100000), (16417/12500)⟩, (16409/100000), (22803/25000), (41571/100000), (8081/12500), (16409/100000), (1509/12500), (338005847899/280000000000), ⟨(116641989/250000000), (2383423777/5000000000)⟩, ⟨(-416772631917551/500000000000000), (39128668147009/62500000000000)⟩⟩,
   [⟨⟨(269/840), (77/240)⟩, [strip269Cell0, strip269Cell1, strip269Cell2, strip269Cell4, strip269Cell6, strip269Cell8, strip269Cell9, strip269Cell10, strip269Cell11]⟩,
    ⟨⟨(77/240), (9/28)⟩, [strip269Cell0, strip269Cell1, strip269Cell3, strip269Cell5, strip269Cell7, strip269Cell8, strip269Cell9, strip269Cell10, strip269Cell11]⟩]⟩

theorem strip269Box0_checked : strip269Box0.check 18 = true := by decide +kernel

def strip269Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip269Box0, strip269Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
