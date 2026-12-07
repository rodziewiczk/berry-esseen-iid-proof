module

public import Eighteen.Cover.Strip318

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip318Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 0 (by decide +kernel)⟩

def strip318Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 1 (by decide +kernel)⟩

def strip318Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 2 (by decide +kernel)⟩

def strip318Box0 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(-130443/100000), (4911/5000)⟩, (1767/20000), (47297/50000), (33509/100000), (49723/100000), (1767/20000), (8167/100000), (610293156747/560000000000), ⟨(60628879/125000000), (4903581689/10000000000)⟩, ⟨(-639637906258227/1000000000000000), (24081489674679/50000000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell0, strip318Cell1, strip318Cell2]⟩]⟩

theorem strip318Box0_checked : strip318Box0.check 18 = true := by decide +kernel

def strip318Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip318Box0, strip318Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
