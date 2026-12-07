module

public import Eighteen.Cover.Strip369

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip369Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(123/280), (37/84)⟩, ⟨0, (1/2)⟩, strip369From0.certified 0 (by decide +kernel)⟩

def strip369Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(123/280), (37/84)⟩, ⟨(-1/2), 0⟩, strip369From0.certified 1 (by decide +kernel)⟩

def strip369Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(123/280), (37/84)⟩, ⟨0, (1/2)⟩, strip369From0.certified 2 (by decide +kernel)⟩

def strip369Box0 : CountCover :=
  ⟨⟨⟨(123/280), (37/84)⟩, ⟨(-90067/100000), (36133/50000)⟩, (3903/100000), (48753/50000), (7603/25000), (7429/20000), (227/6250), (3903/100000), (858006435331/840000000000), ⟨(4963000861/10000000000), (4986233543/10000000000)⟩, ⟨(-449095096517381/1000000000000000), (180167576609219/500000000000000)⟩⟩,
   [⟨⟨(123/280), (37/84)⟩, [strip369Cell0, strip369Cell1, strip369Cell2]⟩]⟩

theorem strip369Box0_checked : strip369Box0.check 18 = true := by decide +kernel

def strip369Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip369Box0, strip369Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
