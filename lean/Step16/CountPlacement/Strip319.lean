module

public import Step16.Cover.Strip319

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip319Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(319/840), (8/21)⟩, ⟨(1/4), (1/2)⟩, strip319From0.certified 0 (by decide +kernel)⟩

def strip319Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 1 (by decide +kernel)⟩

def strip319Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(319/840), (8/21)⟩, ⟨0, (1/4)⟩, strip319From0.certified 2 (by decide +kernel)⟩

def strip319Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(319/840), (8/21)⟩, ⟨(1/4), (1/2)⟩, strip319From0.certified 3 (by decide +kernel)⟩

def strip319Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 4 (by decide +kernel)⟩

def strip319Box0 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(-31197/20000), (14857/12500)⟩, (12541/100000), (367/400), (1238/3125), (56317/100000), (12541/100000), (577/5000), (76158432473/70000000000), ⟨(4853275187/10000000000), (4936251507/10000000000)⟩, ⟨(-153996238263879/200000000000000), (73337888639499/125000000000000)⟩⟩,
   [⟨⟨(319/840), (8/21)⟩, [strip319Cell0, strip319Cell1, strip319Cell2, strip319Cell3, strip319Cell4]⟩]⟩

theorem strip319Box0_checked : strip319Box0.check 16 = true := by decide +kernel

def strip319Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip319Box0, strip319Box0_checked⟩]

end Sharp.Step16.CountPlacement
