module

public import Eighteen.Cover.Strip334

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip334Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 0 (by decide +kernel)⟩

def strip334Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 1 (by decide +kernel)⟩

def strip334Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 2 (by decide +kernel)⟩

def strip334Box0 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(-118003/100000), (89963/100000)⟩, (7101/100000), (23871/25000), (32229/100000), (9203/20000), (7101/100000), (697/10000), (357152507189/336000000000), ⟨(4894059057/10000000000), (4936653599/10000000000)⟩, ⟨(-582539934642797/1000000000000000), (444116167726837/1000000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell0, strip334Cell1, strip334Cell2]⟩]⟩

theorem strip334Box0_checked : strip334Box0.check 18 = true := by decide +kernel

def strip334Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip334Box0, strip334Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
