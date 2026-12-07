module

public import Eighteen.Cover.Strip273

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip273Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/40), (137/420)⟩, ⟨0, (1/8)⟩, strip273From0.certified 0 (by decide +kernel)⟩

def strip273Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/40), (547/1680)⟩, ⟨(1/8), (3/16)⟩, strip273From0.certified 1 (by decide +kernel)⟩

def strip273Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(547/1680), (137/420)⟩, ⟨(1/8), (3/16)⟩, strip273From0.certified 2 (by decide +kernel)⟩

def strip273Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(13/40), (137/420)⟩, ⟨(-13/16), (-3/4)⟩, strip273From0.certified 3 (by decide +kernel)⟩

def strip273Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(13/40), (137/420)⟩, ⟨(-3/4), (-1/2)⟩, strip273From0.certified 4 (by decide +kernel)⟩

def strip273Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(13/40), (137/420)⟩, ⟨(-1/2), 0⟩, strip273From0.certified 5 (by decide +kernel)⟩

def strip273Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(13/40), (137/420)⟩, ⟨0, (1/4)⟩, strip273From0.certified 6 (by decide +kernel)⟩

def strip273Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(13/40), (137/420)⟩, ⟨(1/4), (1/2)⟩, strip273From0.certified 7 (by decide +kernel)⟩

def strip273Box0 : CountCover :=
  ⟨⟨⟨(13/40), (137/420)⟩, ⟨(-84921/50000), (63617/50000)⟩, (3853/25000), (1833/2000), (20189/50000), (31507/50000), (3853/25000), (2897/25000), (836771862819/700000000000), ⟨(2341874249/5000000000), (4778623983/10000000000)⟩, ⟨(-405805527260343/500000000000000), (304001721926511/500000000000000)⟩⟩,
   [⟨⟨(13/40), (547/1680)⟩, [strip273Cell0, strip273Cell1, strip273Cell3, strip273Cell4, strip273Cell5, strip273Cell6, strip273Cell7]⟩,
    ⟨⟨(547/1680), (137/420)⟩, [strip273Cell0, strip273Cell2, strip273Cell3, strip273Cell4, strip273Cell5, strip273Cell6, strip273Cell7]⟩]⟩

theorem strip273Box0_checked : strip273Box0.check 18 = true := by decide +kernel

def strip273Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip273Box0, strip273Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
