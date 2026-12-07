module

public import Eighteen.Cover.Strip389

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip389Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(389/840), (13/28)⟩, ⟨(-1/2), 0⟩, strip389From0.certified 0 (by decide +kernel)⟩

def strip389Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(389/840), (13/28)⟩, ⟨0, (1/2)⟩, strip389From0.certified 1 (by decide +kernel)⟩

def strip389Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(389/840), (13/28)⟩, ⟨(-1/2), 0⟩, strip389From0.certified 2 (by decide +kernel)⟩

def strip389Box0 : CountCover :=
  ⟨⟨⟨(389/840), (13/28)⟩, ⟨(-72913/100000), (6181/10000)⟩, (1929/100000), (98731/100000), (5961/20000), (31357/100000), (887/50000), (1929/100000), (70537315089/70000000000), ⟨(997272357/2000000000), (4997961149/10000000000)⟩, ⟨(-364416341257037/1000000000000000), (30892397861969/100000000000000)⟩⟩,
   [⟨⟨(389/840), (13/28)⟩, [strip389Cell0, strip389Cell1, strip389Cell2]⟩]⟩

theorem strip389Box0_checked : strip389Box0.check 18 = true := by decide +kernel

def strip389Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip389Box0, strip389Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
