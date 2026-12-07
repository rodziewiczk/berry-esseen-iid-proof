module

public import Step15.Cover.Strip218

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip218Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(109/420), (1948498261040447/7500000000000000)⟩, ⟨0, (1/16)⟩, strip218From0.certified 0 (by decide +kernel)⟩

def strip218Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(109/420), (73/280)⟩, ⟨(1/16), (1/8)⟩, strip218From0.certified 1 (by decide +kernel)⟩

def strip218Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(109/420), (73/280)⟩, ⟨(1/8), (3/16)⟩, strip218From0.certified 2 (by decide +kernel)⟩

def strip218Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(109/420), (437/1680)⟩, ⟨(3/16), (1/4)⟩, strip218From0.certified 3 (by decide +kernel)⟩

def strip218Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(437/1680), (73/280)⟩, ⟨(3/16), (1/4)⟩, strip218From0.certified 4 (by decide +kernel)⟩

def strip218Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(109/420), (437/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip218From0.certified 5 (by decide +kernel)⟩

def strip218Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(437/1680), (73/280)⟩, ⟨(-3/4), (-11/16)⟩, strip218From0.certified 6 (by decide +kernel)⟩

def strip218Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(109/420), (73/280)⟩, ⟨(-11/16), (-5/8)⟩, strip218From0.certified 7 (by decide +kernel)⟩

def strip218Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(109/420), (73/280)⟩, ⟨(-5/8), (-1/2)⟩, strip218From0.certified 8 (by decide +kernel)⟩

def strip218Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(109/420), (73/280)⟩, ⟨(-1/2), 0⟩, strip218From0.certified 9 (by decide +kernel)⟩

def strip218Box0 : CountCover :=
  ⟨⟨⟨(109/420), (73/280)⟩, ⟨(18877/50000), (15627/10000)⟩, (29203/100000), (82023/100000), (65533/100000), (46649/50000), (29203/100000), (18049/100000), (12961/9600), ⟨(4383733589/10000000000), (921327333/2000000000)⟩, ⟨(82751738959553/500000000000000), (14397582232791/20000000000000)⟩⟩,
   [⟨⟨(109/420), (1948498261040447/7500000000000000)⟩, [strip218Cell0, strip218Cell1, strip218Cell2, strip218Cell3, strip218Cell5, strip218Cell7, strip218Cell8, strip218Cell9]⟩,
    ⟨⟨(1948498261040447/7500000000000000), (437/1680)⟩, [strip218Cell1, strip218Cell2, strip218Cell3, strip218Cell5, strip218Cell7, strip218Cell8, strip218Cell9]⟩,
    ⟨⟨(437/1680), (73/280)⟩, [strip218Cell1, strip218Cell2, strip218Cell4, strip218Cell6, strip218Cell7, strip218Cell8, strip218Cell9]⟩]⟩

theorem strip218Box0_checked : strip218Box0.check 15 = true := by decide +kernel

def strip218Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip218Box0, strip218Box0_checked⟩]

end Sharp.Step15.CountPlacement
