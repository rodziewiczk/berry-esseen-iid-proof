module

public import Step16.Cover.Strip367

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip367Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 0 (by decide +kernel)⟩

def strip367Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(367/840), (46/105)⟩, ⟨0, (1/2)⟩, strip367From0.certified 1 (by decide +kernel)⟩

def strip367Box0 : CountCover :=
  ⟨⟨⟨(367/840), (46/105)⟩, ⟨(-94917/100000), (38007/50000)⟩, (889/20000), (1937/2000), (7857/25000), (19483/50000), (1033/25000), (889/20000), (358120457393/350000000000), ⟨(99200603/200000000), (4989448121/10000000000)⟩, ⟨(-473583447300957/1000000000000000), (189633954734847/500000000000000)⟩⟩,
   [⟨⟨(367/840), (46/105)⟩, [strip367Cell0, strip367Cell1]⟩]⟩

theorem strip367Box0_checked : strip367Box0.check 16 = true := by decide +kernel

def strip367Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip367Box0, strip367Box0_checked⟩]

end Sharp.Step16.CountPlacement
