module

public import Seventeen.Cover.Strip306

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip306Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(51/140), (6212104428193207/17000000000000000)⟩, ⟨0, (1/2)⟩, strip306From0.certified 0 (by decide +kernel)⟩

def strip306Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 1 (by decide +kernel)⟩

def strip306Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(51/140), (307/840)⟩, ⟨0, (1/2)⟩, strip306From0.certified 2 (by decide +kernel)⟩

def strip306Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 3 (by decide +kernel)⟩

def strip306Box0 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(-145803/100000), (684/625)⟩, (2819/25000), (5811/6250), (18187/50000), (13627/25000), (2819/25000), (9883/100000), (779409913503/700000000000), ⟨(1203073233/2500000000), (4884017669/10000000000)⟩, ⟨(-712104428193207/1000000000000000), (835167021399/1562500000000)⟩⟩,
   [⟨⟨(51/140), (6212104428193207/17000000000000000)⟩, [strip306Cell0, strip306Cell1, strip306Cell2, strip306Cell3]⟩,
    ⟨⟨(6212104428193207/17000000000000000), (307/840)⟩, [strip306Cell1, strip306Cell2, strip306Cell3]⟩]⟩

theorem strip306Box0_checked : strip306Box0.check 17 = true := by decide +kernel

def strip306Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip306Box0, strip306Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
