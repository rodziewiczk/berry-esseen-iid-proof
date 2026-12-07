module

public import Eighteen.Cover.Strip299

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip299Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 0 (by decide +kernel)⟩

def strip299Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(299/840), (5/14)⟩, ⟨0, (1/2)⟩, strip299From0.certified 1 (by decide +kernel)⟩

def strip299Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 2 (by decide +kernel)⟩

def strip299Box0 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-29109/20000), (108811/100000)⟩, (11131/100000), (46757/50000), (35563/100000), (27361/50000), (11131/100000), (9503/100000), (5643409657/5000000000), ⟨(4788008807/10000000000), (971134853/2000000000)⟩, ⟨(-28268764435977/40000000000000), (105670154489783/200000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell0, strip299Cell1, strip299Cell2]⟩]⟩

theorem strip299Box0_checked : strip299Box0.check 18 = true := by decide +kernel

def strip299Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip299Box0, strip299Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
