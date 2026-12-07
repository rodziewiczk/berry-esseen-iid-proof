module

public import Eighteen.Cover.Strip283

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip283Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(283/840), (71/210)⟩, ⟨(1/4), (1/2)⟩, strip283From0.certified 0 (by decide +kernel)⟩

def strip283Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From0.certified 1 (by decide +kernel)⟩

def strip283Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(283/840), (71/210)⟩, ⟨0, (1/4)⟩, strip283From0.certified 2 (by decide +kernel)⟩

def strip283Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(283/840), (71/210)⟩, ⟨(1/4), (1/2)⟩, strip283From0.certified 3 (by decide +kernel)⟩

def strip283Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From0.certified 4 (by decide +kernel)⟩

def strip283Box0 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-79721/50000), (59573/50000)⟩, (3369/25000), (18497/20000), (1192/3125), (29771/50000), (3369/25000), (2667/25000), (87582700709/75000000000), ⟨(4726520319/10000000000), (601136313/1250000000)⟩, ⟨(-47923188008673/62500000000000), (35811493574349/62500000000000)⟩⟩,
   [⟨⟨(283/840), (71/210)⟩, [strip283Cell0, strip283Cell1, strip283Cell2, strip283Cell3, strip283Cell4]⟩]⟩

theorem strip283Box0_checked : strip283Box0.check 18 = true := by decide +kernel

def strip283Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip283Box0, strip283Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
