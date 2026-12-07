module

public import Step15.Cover.Strip395

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip395Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(79/168), (33/70)⟩, ⟨(-1/2), 0⟩, strip395From0.certified 0 (by decide +kernel)⟩

def strip395Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(79/168), (33/70)⟩, ⟨0, (1/2)⟩, strip395From0.certified 1 (by decide +kernel)⟩

def strip395Box0 : CountCover :=
  ⟨⟨⟨(79/168), (33/70)⟩, ⟨(-70813/100000), (30737/50000)⟩, (171/10000), (49331/50000), (3817/12500), (30963/100000), (311/20000), (171/10000), (351717559419/350000000000), ⟨(499113443/1000000000), (625404461/1250000000)⟩, ⟨(-44286766096793/125000000000000), (19223056917757/62500000000000)⟩⟩,
   [⟨⟨(79/168), (33/70)⟩, [strip395Cell0, strip395Cell1]⟩]⟩

theorem strip395Box0_checked : strip395Box0.check 15 = true := by decide +kernel

def strip395Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip395Box0, strip395Box0_checked⟩]

end Sharp.Step15.CountPlacement
