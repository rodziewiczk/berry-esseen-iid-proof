module

public import Step16.Cover.Strip349

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip349Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 0 (by decide +kernel)⟩

def strip349Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(349/840), (5/12)⟩, ⟨(-1/2), 0⟩, strip349From0.certified 1 (by decide +kernel)⟩

def strip349Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(349/840), (5/12)⟩, ⟨0, (1/2)⟩, strip349From0.certified 2 (by decide +kernel)⟩

def strip349Box0 : CountCover :=
  ⟨⟨⟨(349/840), (5/12)⟩, ⟨(-110899/100000), (86257/100000)⟩, (1571/25000), (23883/25000), (16329/50000), (8803/20000), (6107/100000), (1571/25000), (125082829697/120000000000), ⟨(4928039423/10000000000), (4969738983/10000000000)⟩, ⟨(-551139083475717/1000000000000000), (428674775456631/1000000000000000)⟩⟩,
   [⟨⟨(349/840), (5/12)⟩, [strip349Cell0, strip349Cell1, strip349Cell2]⟩]⟩

theorem strip349Box0_checked : strip349Box0.check 16 = true := by decide +kernel

def strip349Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip349Box0, strip349Box0_checked⟩]

end Sharp.Step16.CountPlacement
