module

public import Step15.Cover.Strip350

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip350Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 0 (by decide +kernel)⟩

def strip350Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 1 (by decide +kernel)⟩

def strip350Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 2 (by decide +kernel)⟩

def strip350Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 3 (by decide +kernel)⟩

def strip350Box0 : CountCover :=
  ⟨⟨⟨(5/12), (117/280)⟩, ⟨(-11401/10000), (8317/20000)⟩, (333/5000), (47503/50000), (8411/25000), (5629/12500), (129/2000), (333/5000), (1457590290881/1400000000000), ⟨(986013297/2000000000), (248843601/500000000)⟩, ⟨(-2837065895001/5000000000000), (2069632229517/10000000000000)⟩⟩,
   [⟨⟨(5/12), (117/280)⟩, [strip350Cell0, strip350Cell1]⟩]⟩

theorem strip350Box0_checked : strip350Box0.check 15 = true := by decide +kernel

def strip350Box1 : CountCover :=
  ⟨⟨⟨(5/12), (117/280)⟩, ⟨(2599/6250), (16089/20000)⟩, (237/6250), (19419/20000), (30913/100000), (41761/100000), (367/10000), (237/6250), (1457590290881/1400000000000), ⟨(986013297/2000000000), (991525191/2000000000)⟩, ⟨(2562648558903/12500000000000), (15952648797999/40000000000000)⟩⟩,
   [⟨⟨(5/12), (117/280)⟩, [strip350Cell2, strip350Cell3]⟩]⟩

theorem strip350Box1_checked : strip350Box1.check 15 = true := by decide +kernel

def strip350Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip350Box0, strip350Box0_checked⟩,
   ⟨strip350Box1, strip350Box1_checked⟩]

end Sharp.Step15.CountPlacement
