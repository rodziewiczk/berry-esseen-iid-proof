module

public import Seventeen.Cover.Strip373

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip373Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(373/840), (187/420)⟩, ⟨0, (1/2)⟩, strip373From0.certified 0 (by decide +kernel)⟩

def strip373Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(373/840), (187/420)⟩, ⟨(-1/2), 0⟩, strip373From0.certified 1 (by decide +kernel)⟩

def strip373Box0 : CountCover :=
  ⟨⟨⟨(373/840), (187/420)⟩, ⟨(-87971/100000), (14259/20000)⟩, (73/2000), (97537/100000), (7661/25000), (36571/100000), (1687/50000), (73/2000), (4276105263763/4200000000000), ⟨(4968594681/10000000000), (2495737329/5000000000)⟩, ⟨(-219552508569459/500000000000000), (35586718574211/100000000000000)⟩⟩,
   [⟨⟨(373/840), (187/420)⟩, [strip373Cell0, strip373Cell1]⟩]⟩

theorem strip373Box0_checked : strip373Box0.check 17 = true := by decide +kernel

def strip373Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip373Box0, strip373Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
