module

public import Step16.Cover.Strip307

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip307Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(307/840), (11/30)⟩, ⟨0, (1/4)⟩, strip307From0.certified 0 (by decide +kernel)⟩

def strip307Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(307/840), (11/30)⟩, ⟨(1/4), (1/2)⟩, strip307From0.certified 1 (by decide +kernel)⟩

def strip307Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 2 (by decide +kernel)⟩

def strip307Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(307/840), (11/30)⟩, ⟨0, (1/4)⟩, strip307From0.certified 3 (by decide +kernel)⟩

def strip307Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(307/840), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 4 (by decide +kernel)⟩

def strip307Box0 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(-9787/6250), (18781/50000)⟩, (6567/50000), (45703/50000), (19569/50000), (14369/25000), (6567/50000), (2871/25000), (333406371569/300000000000), ⟨(2407817189/5000000000), (980675221/2000000000)⟩, ⟨(-9597868387927/12500000000000), (18418061325601/100000000000000)⟩⟩,
   [⟨⟨(307/840), (11/30)⟩, [strip307Cell0, strip307Cell1, strip307Cell2, strip307Cell3]⟩]⟩

theorem strip307Box0_checked : strip307Box0.check 16 = true := by decide +kernel

def strip307Box1 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(37561/100000), (19989/20000)⟩, (1827/25000), (23767/25000), (33197/100000), (12829/25000), (1827/25000), (6511/100000), (333406371569/300000000000), ⟨(2407817189/5000000000), (243305221/500000000)⟩, ⟨(90440021436029/500000000000000), (4863428062569/10000000000000)⟩⟩,
   [⟨⟨(307/840), (11/30)⟩, [strip307Cell4]⟩]⟩

theorem strip307Box1_checked : strip307Box1.check 16 = true := by decide +kernel

def strip307Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip307Box0, strip307Box0_checked⟩,
   ⟨strip307Box1, strip307Box1_checked⟩]

end Sharp.Step16.CountPlacement
