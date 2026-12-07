module

public import Step16.Cover.Strip314

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip314Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(157/420), (3/8)⟩, ⟨(1/4), (1/2)⟩, strip314From0.certified 0 (by decide +kernel)⟩

def strip314Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 1 (by decide +kernel)⟩

def strip314Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 2 (by decide +kernel)⟩

def strip314Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 3 (by decide +kernel)⟩

def strip314Box0 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(-72807/50000), (7523/20000)⟩, (5629/50000), (18493/20000), (37089/100000), (1353/2500), (5629/50000), (10159/100000), (87787622511/80000000000), ⟨(4838139763/10000000000), (1228340471/2500000000)⟩, ⟨(-89431784672097/125000000000000), (9240805363333/50000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell0, strip314Cell1, strip314Cell2]⟩]⟩

theorem strip314Box0_checked : strip314Box0.check 16 = true := by decide +kernel

def strip314Box1 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(18807/50000), (101987/100000)⟩, (7619/100000), (47469/50000), (34297/100000), (12831/25000), (7619/100000), (6919/100000), (87787622511/80000000000), ⟨(4838139763/10000000000), (4890162319/10000000000)⟩, ⟨(90990894522741/500000000000000), (498732984427853/1000000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell3]⟩]⟩

theorem strip314Box1_checked : strip314Box1.check 16 = true := by decide +kernel

def strip314Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip314Box0, strip314Box0_checked⟩,
   ⟨strip314Box1, strip314Box1_checked⟩]

end Sharp.Step16.CountPlacement
