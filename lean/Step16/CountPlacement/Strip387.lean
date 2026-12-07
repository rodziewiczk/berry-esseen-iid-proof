module

public import Step16.Cover.Strip387

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip387Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(129/280), (7384469509829641/16000000000000000)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 0 (by decide +kernel)⟩

def strip387Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(129/280), (97/210)⟩, ⟨0, (1/2)⟩, strip387From0.certified 1 (by decide +kernel)⟩

def strip387Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(129/280), (97/210)⟩, ⟨(-1/2), 0⟩, strip387From0.certified 2 (by decide +kernel)⟩

def strip387Box0 : CountCover :=
  ⟨⟨⟨(129/280), (97/210)⟩, ⟨(-76889/100000), (64813/100000)⟩, (2373/100000), (24569/25000), (15231/50000), (823/2500), (1083/50000), (2373/100000), (264793489727/262500000000), ⟨(155766951/312500000), (5000318769/10000000000)⟩, ⟨(-384469509829641/1000000000000000), (324085660375197/1000000000000000)⟩⟩,
   [⟨⟨(129/280), (7384469509829641/16000000000000000)⟩, [strip387Cell0, strip387Cell1, strip387Cell2]⟩,
    ⟨⟨(7384469509829641/16000000000000000), (97/210)⟩, [strip387Cell1, strip387Cell2]⟩]⟩

theorem strip387Box0_checked : strip387Box0.check 16 = true := by decide +kernel

def strip387Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip387Box0, strip387Box0_checked⟩]

end Sharp.Step16.CountPlacement
