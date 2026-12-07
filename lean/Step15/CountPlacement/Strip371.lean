module

public import Step15.Cover.Strip371

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip371Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(53/120), (31/70)⟩, ⟨0, (1/2)⟩, strip371From0.certified 0 (by decide +kernel)⟩

def strip371Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(53/120), (31/70)⟩, ⟨(-1/2), 0⟩, strip371From0.certified 1 (by decide +kernel)⟩

def strip371Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(53/120), (31/70)⟩, ⟨(-1/2), 0⟩, strip371From0.certified 2 (by decide +kernel)⟩

def strip371Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(3315524641947179/7500000000000000), (31/70)⟩, ⟨0, (1/2)⟩, strip371From0.certified 3 (by decide +kernel)⟩

def strip371Box0 : CountCover :=
  ⟨⟨⟨(53/120), (31/70)⟩, ⟨(-93387/100000), (8481/20000)⟩, (851/20000), (48401/50000), (15891/50000), (38599/100000), (49/1250), (851/20000), (356909929933/350000000000), ⟨(2482927819/5000000000), (4995711767/10000000000)⟩, ⟨(-466534534784829/1000000000000000), (42368631495927/200000000000000)⟩⟩,
   [⟨⟨(53/120), (31/70)⟩, [strip371Cell0, strip371Cell1]⟩]⟩

theorem strip371Box0_checked : strip371Box0.check 15 = true := by decide +kernel

def strip371Box1 : CountCover :=
  ⟨⟨⟨(53/120), (31/70)⟩, ⟨(10601/25000), (37007/50000)⟩, (2633/100000), (98093/100000), (31071/100000), (37673/100000), (601/25000), (2633/100000), (356909929933/350000000000), ⟨(2482927819/5000000000), (4984877403/10000000000)⟩, ⟨(26321517809219/125000000000000), (184475358052821/500000000000000)⟩⟩,
   [⟨⟨(53/120), (3315524641947179/7500000000000000)⟩, [strip371Cell2]⟩,
    ⟨⟨(3315524641947179/7500000000000000), (31/70)⟩, [strip371Cell2, strip371Cell3]⟩]⟩

theorem strip371Box1_checked : strip371Box1.check 15 = true := by decide +kernel

def strip371Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip371Box0, strip371Box0_checked⟩,
   ⟨strip371Box1, strip371Box1_checked⟩]

end Sharp.Step15.CountPlacement
