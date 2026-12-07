module

public import Step16.Cover.Strip362

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip362Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 0 (by decide +kernel)⟩

def strip362Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 1 (by decide +kernel)⟩

def strip362Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 2 (by decide +kernel)⟩

def strip362Box0 : CountCover :=
  ⟨⟨⟨(181/420), (121/280)⟩, ⟨(-99343/100000), (78817/100000)⟩, (991/20000), (9649/10000), (31727/100000), (40399/100000), (4659/100000), (991/20000), (2878200491169/2800000000000), ⟨(4952094771/10000000000), (4984900031/10000000000)⟩, ⟨(-495214923779633/1000000000000000), (392894865743327/1000000000000000)⟩⟩,
   [⟨⟨(181/420), (121/280)⟩, [strip362Cell0, strip362Cell1, strip362Cell2]⟩]⟩

theorem strip362Box0_checked : strip362Box0.check 16 = true := by decide +kernel

def strip362Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip362Box0, strip362Box0_checked⟩]

end Sharp.Step16.CountPlacement
