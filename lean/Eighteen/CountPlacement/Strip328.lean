module

public import Eighteen.Cover.Strip328

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip328Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 0 (by decide +kernel)⟩

def strip328Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(41/105), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 1 (by decide +kernel)⟩

def strip328Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 2 (by decide +kernel)⟩

def strip328Cell3 : CountRectangle :=
  ⟨3, 8, ⟨(293401143016823/750000000000000), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 3 (by decide +kernel)⟩

def strip328Box0 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(-61363/50000), (93069/100000)⟩, (7741/100000), (47573/50000), (1021/3125), (11859/25000), (7741/100000), (1489/20000), (160862860469/150000000000), ⟨(4878570847/10000000000), (615635399/1250000000)⟩, ⟨(-37777234988837/62500000000000), (57296570949531/125000000000000)⟩⟩,
   [⟨⟨(41/105), (293401143016823/750000000000000)⟩, [strip328Cell0, strip328Cell1, strip328Cell2]⟩,
    ⟨⟨(293401143016823/750000000000000), (47/120)⟩, [strip328Cell0, strip328Cell1, strip328Cell2, strip328Cell3]⟩]⟩

theorem strip328Box0_checked : strip328Box0.check 18 = true := by decide +kernel

def strip328Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip328Box0, strip328Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
