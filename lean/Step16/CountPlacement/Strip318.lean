module

public import Step16.Cover.Strip318

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip318Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 0 (by decide +kernel)⟩

def strip318Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 1 (by decide +kernel)⟩

def strip318Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 2 (by decide +kernel)⟩

def strip318Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 3 (by decide +kernel)⟩

def strip318Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 4 (by decide +kernel)⟩

def strip318Box0 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(-35173/25000), (7523/20000)⟩, (209/2000), (92923/100000), (36299/100000), (26297/50000), (209/2000), (4791/50000), (610293156747/560000000000), ⟨(60628879/125000000), (2460051069/5000000000)⟩, ⟨(-86527376249937/125000000000000), (18506964192087/100000000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell0, strip318Cell1, strip318Cell2]⟩]⟩

theorem strip318Box0_checked : strip318Box0.check 16 = true := by decide +kernel

def strip318Box1 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(18807/50000), (95873/100000)⟩, (1643/25000), (47743/50000), (6539/20000), (49181/100000), (1643/25000), (6101/100000), (610293156747/560000000000), ⟨(60628879/125000000), (4895409079/10000000000)⟩, ⟨(1140247327353/6250000000000), (469337554630967/1000000000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell3, strip318Cell4]⟩]⟩

theorem strip318Box1_checked : strip318Box1.check 16 = true := by decide +kernel

def strip318Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip318Box0, strip318Box0_checked⟩,
   ⟨strip318Box1, strip318Box1_checked⟩]

end Sharp.Step16.CountPlacement
