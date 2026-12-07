module

public import Eighteen.Cover.Strip371

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip371Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(53/120), (31/70)⟩, ⟨(-1/2), 0⟩, strip371From0.certified 0 (by decide +kernel)⟩

def strip371Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(53/120), (31/70)⟩, ⟨0, (1/2)⟩, strip371From0.certified 1 (by decide +kernel)⟩

def strip371Box0 : CountCover :=
  ⟨⟨⟨(53/120), (31/70)⟩, ⟨(-22099/25000), (71243/100000)⟩, (371/10000), (48813/50000), (607/2000), (36599/100000), (3443/100000), (371/10000), (356909929933/350000000000), ⟨(2482927819/5000000000), (997588703/2000000000)⟩, ⟨(-22045712747597/50000000000000), (71071211967829/200000000000000)⟩⟩,
   [⟨⟨(53/120), (31/70)⟩, [strip371Cell0, strip371Cell1]⟩]⟩

theorem strip371Box0_checked : strip371Box0.check 18 = true := by decide +kernel

def strip371Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip371Box0, strip371Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
