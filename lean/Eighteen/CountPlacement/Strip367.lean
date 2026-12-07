module

public import Eighteen.Cover.Strip367

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip367Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(367/840), (46/105)⟩, ⟨0, (1/2)⟩, strip367From0.certified 0 (by decide +kernel)⟩

def strip367Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 1 (by decide +kernel)⟩

def strip367Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(367/840), (46/105)⟩, ⟨0, (1/2)⟩, strip367From0.certified 2 (by decide +kernel)⟩

def strip367Box0 : CountCover :=
  ⟨⟨⟨(367/840), (46/105)⟩, ⟨(-18347/20000), (36647/50000)⟩, (128/3125), (48693/50000), (30491/100000), (37691/100000), (239/6250), (128/3125), (358120457393/350000000000), ⟨(99200603/200000000), (4984409253/10000000000)⟩, ⟨(-91448956564791/200000000000000), (182663645894691/500000000000000)⟩⟩,
   [⟨⟨(367/840), (46/105)⟩, [strip367Cell0, strip367Cell1, strip367Cell2]⟩]⟩

theorem strip367Box0_checked : strip367Box0.check 18 = true := by decide +kernel

def strip367Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip367Box0, strip367Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
