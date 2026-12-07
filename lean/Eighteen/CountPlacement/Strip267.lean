module

public import Eighteen.Cover.Strip267

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip267Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 0 (by decide +kernel)⟩

def strip267Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(89/280), (67/210)⟩, ⟨0, (1/16)⟩, strip267From0.certified 1 (by decide +kernel)⟩

def strip267Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(89/280), (107/336)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 2 (by decide +kernel)⟩

def strip267Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(107/336), (67/210)⟩, ⟨(1/16), (1/8)⟩, strip267From0.certified 3 (by decide +kernel)⟩

def strip267Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(89/280), (107/336)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 4 (by decide +kernel)⟩

def strip267Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(107/336), (67/210)⟩, ⟨(1/8), (3/16)⟩, strip267From0.certified 5 (by decide +kernel)⟩

def strip267Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(89/280), (107/336)⟩, ⟨(-13/16), (-3/4)⟩, strip267From0.certified 6 (by decide +kernel)⟩

def strip267Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(107/336), (67/210)⟩, ⟨(-13/16), (-3/4)⟩, strip267From0.certified 7 (by decide +kernel)⟩

def strip267Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(89/280), (67/210)⟩, ⟨(-3/4), (-1/2)⟩, strip267From0.certified 8 (by decide +kernel)⟩

def strip267Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(89/280), (67/210)⟩, ⟨(-1/2), 0⟩, strip267From0.certified 9 (by decide +kernel)⟩

def strip267Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(89/280), (67/210)⟩, ⟨0, (1/4)⟩, strip267From0.certified 10 (by decide +kernel)⟩

def strip267Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(89/280), (67/210)⟩, ⟨(1/4), (1/2)⟩, strip267From0.certified 11 (by decide +kernel)⟩

def strip267Box0 : CountCover :=
  ⟨⟨⟨(89/280), (67/210)⟩, ⟨(-44463/25000), (133809/100000)⟩, (8509/50000), (45469/50000), (21121/50000), (13117/20000), (8509/50000), (1239/10000), (1353015672789201411061123664975605975848388413133231/1115535184220131941173177146934606083047746250000000), ⟨(2328218093/5000000000), (4761414499/10000000000)⟩, ⟨(-211706772869037/250000000000000), (637120112696691/1000000000000000)⟩⟩,
   [⟨⟨(89/280), (107/336)⟩, [strip267Cell0, strip267Cell1, strip267Cell2, strip267Cell4, strip267Cell6, strip267Cell8, strip267Cell9, strip267Cell10, strip267Cell11]⟩,
    ⟨⟨(107/336), (67/210)⟩, [strip267Cell0, strip267Cell1, strip267Cell3, strip267Cell5, strip267Cell7, strip267Cell8, strip267Cell9, strip267Cell10, strip267Cell11]⟩]⟩

theorem strip267Box0_checked : strip267Box0.check 18 = true := by decide +kernel

def strip267Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip267Box0, strip267Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
