module

public import Eighteen.Cover.Strip296

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip296Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 0 (by decide +kernel)⟩

def strip296Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(37/105), (99/280)⟩, ⟨0, (1/4)⟩, strip296From0.certified 1 (by decide +kernel)⟩

def strip296Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(37/105), (99/280)⟩, ⟨(1/4), (1/2)⟩, strip296From0.certified 2 (by decide +kernel)⟩

def strip296Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 3 (by decide +kernel)⟩

def strip296Box0 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-29621/20000), (110689/100000)⟩, (5771/50000), (5833/6250), (3603/10000), (27801/50000), (5771/50000), (2433/25000), (198721638779/175000000000), ⟨(4777118553/10000000000), (4847379661/10000000000)⟩, ⟨(-143584232938481/200000000000000), (536551607296429/1000000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell0, strip296Cell1, strip296Cell2, strip296Cell3]⟩]⟩

theorem strip296Box0_checked : strip296Box0.check 18 = true := by decide +kernel

def strip296Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip296Box0, strip296Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
