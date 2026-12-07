module

public import Seventeen.Cover.Strip362

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip362Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 0 (by decide +kernel)⟩

def strip362Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 1 (by decide +kernel)⟩

def strip362Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 2 (by decide +kernel)⟩

def strip362Box0 : CountCover :=
  ⟨⟨⟨(181/420), (121/280)⟩, ⟨(-97411/100000), (38583/50000)⟩, (237/5000), (4841/5000), (1949/6250), (19817/50000), (4459/100000), (237/5000), (2878200491169/2800000000000), ⟨(4952094771/10000000000), (4981803323/10000000000)⟩, ⟨(-485282443496753/1000000000000000), (192212917611309/500000000000000)⟩⟩,
   [⟨⟨(181/420), (121/280)⟩, [strip362Cell0, strip362Cell1, strip362Cell2]⟩]⟩

theorem strip362Box0_checked : strip362Box0.check 17 = true := by decide +kernel

def strip362Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip362Box0, strip362Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
