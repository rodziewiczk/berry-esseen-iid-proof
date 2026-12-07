module

public import Eighteen.Cover.Strip302

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip302Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 0 (by decide +kernel)⟩

def strip302Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(151/420), (101/280)⟩, ⟨0, (1/2)⟩, strip302From0.certified 1 (by decide +kernel)⟩

def strip302Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 2 (by decide +kernel)⟩

def strip302Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(1079878215393851/3000000000000000), (101/280)⟩, ⟨0, (1/2)⟩, strip302From0.certified 3 (by decide +kernel)⟩

def strip302Box0 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-17889/12500), (53531/50000)⟩, (10743/100000), (93689/100000), (35191/100000), (1077/2000), (10743/100000), (9297/100000), (448806594761/400000000000), ⟨(4798608547/10000000000), (4863823837/10000000000)⟩, ⟨(-87008944620093/125000000000000), (260365353818447/500000000000000)⟩⟩,
   [⟨⟨(151/420), (1079878215393851/3000000000000000)⟩, [strip302Cell0, strip302Cell1, strip302Cell2]⟩,
    ⟨⟨(1079878215393851/3000000000000000), (101/280)⟩, [strip302Cell0, strip302Cell1, strip302Cell2, strip302Cell3]⟩]⟩

theorem strip302Box0_checked : strip302Box0.check 18 = true := by decide +kernel

def strip302Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip302Box0, strip302Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
