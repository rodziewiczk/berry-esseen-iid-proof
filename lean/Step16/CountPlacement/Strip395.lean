module

public import Step16.Cover.Strip395

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip395Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(79/168), (33/70)⟩, ⟨0, (1/2)⟩, strip395From0.certified 0 (by decide +kernel)⟩

def strip395Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(79/168), (33/70)⟩, ⟨(-1/2), 0⟩, strip395From0.certified 1 (by decide +kernel)⟩

def strip395Box0 : CountCover :=
  ⟨⟨⟨(79/168), (33/70)⟩, ⟨(-69477/100000), (60283/100000)⟩, (783/50000), (98841/100000), (30199/100000), (30397/100000), (179/12500), (783/50000), (351717559419/350000000000), ⟨(499113443/1000000000), (5001623971/10000000000)⟩, ⟨(-347497828633167/1000000000000000), (301512897843793/1000000000000000)⟩⟩,
   [⟨⟨(79/168), (33/70)⟩, [strip395Cell0, strip395Cell1]⟩]⟩

theorem strip395Box0_checked : strip395Box0.check 16 = true := by decide +kernel

def strip395Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip395Box0, strip395Box0_checked⟩]

end Sharp.Step16.CountPlacement
