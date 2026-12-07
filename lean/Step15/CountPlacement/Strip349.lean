module

public import Step15.Cover.Strip349

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip349Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 0 (by decide +kernel)⟩

def strip349Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 1 (by decide +kernel)⟩

def strip349Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 2 (by decide +kernel)⟩

def strip349Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 3 (by decide +kernel)⟩

def strip349Box0 : CountCover :=
  ⟨⟨⟨(349/840), (5/12)⟩, ⟨(-57613/50000), (8317/20000)⟩, (6801/100000), (94903/100000), (33767/100000), (5673/12500), (6607/100000), (6801/100000), (125082829697/120000000000), ⟨(4928039423/10000000000), (1243959293/2500000000)⟩, ⟨(-71668226747609/125000000000000), (10346009439881/50000000000000)⟩⟩,
   [⟨⟨(349/840), (5/12)⟩, [strip349Cell0, strip349Cell1]⟩]⟩

theorem strip349Box0_checked : strip349Box0.check 15 = true := by decide +kernel

def strip349Box1 : CountCover :=
  ⟨⟨⟨(349/840), (5/12)⟩, ⟨(2599/6250), (80933/100000)⟩, (773/20000), (97037/100000), (7743/25000), (21007/50000), (3/80), (773/20000), (125082829697/120000000000), ⟨(4928039423/10000000000), (4956129763/10000000000)⟩, ⟨(12807974460377/62500000000000), (401114450108879/1000000000000000)⟩⟩,
   [⟨⟨(349/840), (5/12)⟩, [strip349Cell2, strip349Cell3]⟩]⟩

theorem strip349Box1_checked : strip349Box1.check 15 = true := by decide +kernel

def strip349Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip349Box0, strip349Box0_checked⟩,
   ⟨strip349Box1, strip349Box1_checked⟩]

end Sharp.Step15.CountPlacement
