module

public import Eighteen.Cover.Strip373

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip373Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(373/840), (187/420)⟩, ⟨(-1/2), 0⟩, strip373From0.certified 0 (by decide +kernel)⟩

def strip373Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(373/840), (187/420)⟩, ⟨0, (1/2)⟩, strip373From0.certified 1 (by decide +kernel)⟩

def strip373Box0 : CountCover :=
  ⟨⟨⟨(373/840), (187/420)⟩, ⟨(-86701/100000), (14041/20000)⟩, (1757/50000), (97747/100000), (30271/100000), (7207/20000), (651/20000), (1757/50000), (4276105263763/4200000000000), ⟨(4968594681/10000000000), (4989522583/10000000000)⟩, ⟨(-432596597468683/1000000000000000), (70057886587903/200000000000000)⟩⟩,
   [⟨⟨(373/840), (187/420)⟩, [strip373Cell0, strip373Cell1]⟩]⟩

theorem strip373Box0_checked : strip373Box0.check 18 = true := by decide +kernel

def strip373Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip373Box0, strip373Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
