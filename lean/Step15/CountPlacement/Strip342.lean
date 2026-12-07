module

public import Step15.Cover.Strip342

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip342Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 0 (by decide +kernel)⟩

def strip342Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 1 (by decide +kernel)⟩

def strip342Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 2 (by decide +kernel)⟩

def strip342Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 3 (by decide +kernel)⟩

def strip342Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 4 (by decide +kernel)⟩

def strip342Box0 : CountCover :=
  ⟨⟨⟨(57/140), (49/120)⟩, ⟨(-35231/25000), (41541/100000)⟩, (9759/100000), (92979/100000), (3833/10000), (6491/12500), (2419/25000), (9759/100000), (1261718442821/1200000000000), ⟨(4913018939/10000000000), (1245249027/2500000000)⟩, ⟨(-43871368470237/62500000000000), (51728889830607/250000000000000)⟩⟩,
   [⟨⟨(57/140), (49/120)⟩, [strip342Cell0, strip342Cell1, strip342Cell2]⟩]⟩

theorem strip342Box0_checked : strip342Box0.check 15 = true := by decide +kernel

def strip342Box1 : CountCover :=
  ⟨⟨⟨(57/140), (49/120)⟩, ⟨(2077/5000), (84357/100000)⟩, (873/20000), (24159/25000), (6267/20000), (21881/50000), (4323/100000), (873/20000), (1261718442821/1200000000000), ⟨(4913018939/10000000000), (1236191789/2500000000)⟩, ⟨(10204340336303/50000000000000), (104281430744673/250000000000000)⟩⟩,
   [⟨⟨(57/140), (49/120)⟩, [strip342Cell3, strip342Cell4]⟩]⟩

theorem strip342Box1_checked : strip342Box1.check 15 = true := by decide +kernel

def strip342Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip342Box0, strip342Box0_checked⟩,
   ⟨strip342Box1, strip342Box1_checked⟩]

end Sharp.Step15.CountPlacement
