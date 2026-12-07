module

public import Seventeen.Cover.Strip387

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip387Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(129/280), (97/210)⟩, ⟨0, (1/2)⟩, strip387From0.certified 0 (by decide +kernel)⟩

def strip387Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(129/280), (97/210)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 1 (by decide +kernel)⟩

def strip387Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(129/280), (97/210)⟩, ⟨0, (1/2)⟩, strip387From0.certified 2 (by decide +kernel)⟩

def strip387Box0 : CountCover :=
  ⟨⟨⟨(129/280), (97/210)⟩, ⟨(-75677/100000), (7969/12500)⟩, (2243/100000), (12307/12500), (3767/12500), (32383/100000), (513/25000), (2243/100000), (264793489727/262500000000), ⟨(155766951/312500000), (4998681473/10000000000)⟩, ⟨(-378285217832221/1000000000000000), (39834492658337/125000000000000)⟩⟩,
   [⟨⟨(129/280), (97/210)⟩, [strip387Cell0, strip387Cell1, strip387Cell2]⟩]⟩

theorem strip387Box0_checked : strip387Box0.check 17 = true := by decide +kernel

def strip387Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip387Box0, strip387Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
