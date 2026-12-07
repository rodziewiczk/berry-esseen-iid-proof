module

public import Step16.Cover.Strip365

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip365Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 0 (by decide +kernel)⟩

def strip365Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 1 (by decide +kernel)⟩

def strip365Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 2 (by decide +kernel)⟩

def strip365Box0 : CountCover :=
  ⟨⟨⟨(73/168), (61/140)⟩, ⟨(-24169/25000), (38559/50000)⟩, (929/20000), (96707/100000), (31543/100000), (39529/100000), (217/5000), (929/20000), (205007634357/200000000000), ⟨(77452239/156250000), (997537913/2000000000)⟩, ⟨(-24109493819297/50000000000000), (38464064387367/100000000000000)⟩⟩,
   [⟨⟨(73/168), (61/140)⟩, [strip365Cell0, strip365Cell1, strip365Cell2]⟩]⟩

theorem strip365Box0_checked : strip365Box0.check 16 = true := by decide +kernel

def strip365Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip365Box0, strip365Box0_checked⟩]

end Sharp.Step16.CountPlacement
