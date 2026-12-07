module

public import Eighteen.Cover.Strip395

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip395Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(79/168), (33/70)⟩, ⟨0, (1/2)⟩, strip395From0.certified 0 (by decide +kernel)⟩

def strip395Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(79/168), (33/70)⟩, ⟨(-1/2), 0⟩, strip395From0.certified 1 (by decide +kernel)⟩

def strip395Box0 : CountCover :=
  ⟨⟨⟨(79/168), (33/70)⟩, ⟨(-67533/100000), (366/625)⟩, (667/50000), (24777/25000), (29657/100000), (2951/10000), (1233/100000), (667/50000), (351717559419/350000000000), ⟨(499113443/1000000000), (499924779/1000000000)⟩, ⟨(-33761420100207/100000000000000), (91486234557/312500000000)⟩⟩,
   [⟨⟨(79/168), (33/70)⟩, [strip395Cell0, strip395Cell1]⟩]⟩

theorem strip395Box0_checked : strip395Box0.check 18 = true := by decide +kernel

def strip395Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip395Box0, strip395Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
