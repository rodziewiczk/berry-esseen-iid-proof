module

public import Eighteen.Cover.Strip387

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip387Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(129/280), (97/210)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 0 (by decide +kernel)⟩

def strip387Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(129/280), (97/210)⟩, ⟨0, (1/2)⟩, strip387From0.certified 1 (by decide +kernel)⟩

def strip387Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(129/280), (97/210)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 2 (by decide +kernel)⟩

def strip387Box0 : CountCover :=
  ⟨⟨⟨(129/280), (97/210)⟩, ⟨(-74679/100000), (62883/100000)⟩, (133/6250), (49303/50000), (373/1250), (1997/6250), (1957/100000), (133/6250), (264793489727/262500000000), ⟨(155766951/312500000), (4997309027/10000000000)⟩, ⟨(-373194040827333/1000000000000000), (314245783544841/1000000000000000)⟩⟩,
   [⟨⟨(129/280), (97/210)⟩, [strip387Cell0, strip387Cell1, strip387Cell2]⟩]⟩

theorem strip387Box0_checked : strip387Box0.check 18 = true := by decide +kernel

def strip387Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip387Box0, strip387Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
