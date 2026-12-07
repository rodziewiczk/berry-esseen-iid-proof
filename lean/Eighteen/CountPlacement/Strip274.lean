module

public import Eighteen.Cover.Strip274

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip274Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/8)⟩, strip274From0.certified 0 (by decide +kernel)⟩

def strip274Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(137/420), (183/560)⟩, ⟨(1/8), (3/16)⟩, strip274From0.certified 1 (by decide +kernel)⟩

def strip274Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(183/560), (55/168)⟩, ⟨(1/8), (3/16)⟩, strip274From0.certified 2 (by decide +kernel)⟩

def strip274Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(137/420), (55/168)⟩, ⟨(-13/16), (-3/4)⟩, strip274From0.certified 3 (by decide +kernel)⟩

def strip274Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(137/420), (55/168)⟩, ⟨(-3/4), (-1/2)⟩, strip274From0.certified 4 (by decide +kernel)⟩

def strip274Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 5 (by decide +kernel)⟩

def strip274Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(137/420), (55/168)⟩, ⟨0, (1/4)⟩, strip274From0.certified 6 (by decide +kernel)⟩

def strip274Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(137/420), (55/168)⟩, ⟨(1/4), (1/2)⟩, strip274From0.certified 7 (by decide +kernel)⟩

def strip274Box0 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-168683/100000), (126319/100000)⟩, (1519/10000), (91747/100000), (40123/100000), (31337/50000), (1519/10000), (287/2500), (667805993419/560000000000), ⟨(2344089639/5000000000), (4781647763/10000000000)⟩, ⟨(-806582689606129/1000000000000000), (604012963774397/1000000000000000)⟩⟩,
   [⟨⟨(137/420), (183/560)⟩, [strip274Cell0, strip274Cell1, strip274Cell3, strip274Cell4, strip274Cell5, strip274Cell6, strip274Cell7]⟩,
    ⟨⟨(183/560), (55/168)⟩, [strip274Cell0, strip274Cell2, strip274Cell3, strip274Cell4, strip274Cell5, strip274Cell6, strip274Cell7]⟩]⟩

theorem strip274Box0_checked : strip274Box0.check 18 = true := by decide +kernel

def strip274Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip274Box0, strip274Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
