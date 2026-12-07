module

public import Step15.Cover.Strip387

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip387Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(129/280), (97/210)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 0 (by decide +kernel)⟩

def strip387Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(129/280), (97/210)⟩, ⟨0, (1/2)⟩, strip387From0.certified 1 (by decide +kernel)⟩

def strip387Box0 : CountCover :=
  ⟨⟨⟨(129/280), (97/210)⟩, ⟨(-9809/12500), (13241/20000)⟩, (1271/50000), (98051/100000), (193/625), (1049/3125), (2307/100000), (1271/50000), (264793489727/262500000000), ⟨(155766951/312500000), (5002433603/10000000000)⟩, ⟨(-49068871211827/125000000000000), (66237223337323/200000000000000)⟩⟩,
   [⟨⟨(129/280), (97/210)⟩, [strip387Cell0, strip387Cell1]⟩]⟩

theorem strip387Box0_checked : strip387Box0.check 15 = true := by decide +kernel

def strip387Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip387Box0, strip387Box0_checked⟩]

end Sharp.Step15.CountPlacement
