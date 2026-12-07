module

public import Seventeen.Cover.Strip349

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip349Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 0 (by decide +kernel)⟩

def strip349Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 1 (by decide +kernel)⟩

def strip349Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(1416502512745511/3400000000000000), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 2 (by decide +kernel)⟩

def strip349Box0 : CountCover :=
  ⟨⟨⟨(349/840), (5/12)⟩, ⟨(-108227/100000), (84077/100000)⟩, (5967/100000), (4799/5000), (15971/50000), (43073/100000), (1451/25000), (5967/100000), (125082829697/120000000000), ⟨(4928039423/10000000000), (993107357/2000000000)⟩, ⟨(-107481029926039/200000000000000), (83497487254489/200000000000000)⟩⟩,
   [⟨⟨(349/840), (1416502512745511/3400000000000000)⟩, [strip349Cell0, strip349Cell1]⟩,
    ⟨⟨(1416502512745511/3400000000000000), (5/12)⟩, [strip349Cell0, strip349Cell1, strip349Cell2]⟩]⟩

theorem strip349Box0_checked : strip349Box0.check 17 = true := by decide +kernel

def strip349Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip349Box0, strip349Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
