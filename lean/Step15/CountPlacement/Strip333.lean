module

public import Step15.Cover.Strip333

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip333Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 0 (by decide +kernel)⟩

def strip333Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 1 (by decide +kernel)⟩

def strip333Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 2 (by decide +kernel)⟩

def strip333Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 3 (by decide +kernel)⟩

def strip333Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 4 (by decide +kernel)⟩

def strip333Box0 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(-117277/100000), (-15209/20000)⟩, (199/4000), (24059/25000), (32203/100000), (23053/50000), (199/4000), (39/800), (93142164529/87500000000), ⟨(611444191/1250000000), (4927827181/10000000000)⟩, ⟨(-577920788306137/1000000000000000), (-9299454700919/25000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell0, strip333Cell1]⟩]⟩

theorem strip333Box0_checked : strip333Box0.check 15 = true := by decide +kernel

def strip333Box1 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(-38023/50000), (40899/100000)⟩, (4939/50000), (92779/100000), (3687/10000), (3243/6250), (4939/50000), (9647/100000), (93142164529/87500000000), ⟨(611444191/1250000000), (1240220429/2500000000)⟩, ⟨(-47156901371867/125000000000000), (50723775325671/250000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell2, strip333Cell3]⟩]⟩

theorem strip333Box1_checked : strip333Box1.check 15 = true := by decide +kernel

def strip333Box2 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(20449/50000), (17811/20000)⟩, (1291/25000), (19213/20000), (15971/50000), (46069/100000), (1291/25000), (5071/100000), (93142164529/87500000000), ⟨(611444191/1250000000), (492910547/1000000000)⟩, ⟨(12503422261759/62500000000000), (8779229752617/20000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell4]⟩]⟩

theorem strip333Box2_checked : strip333Box2.check 15 = true := by decide +kernel

def strip333Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip333Box0, strip333Box0_checked⟩,
   ⟨strip333Box1, strip333Box1_checked⟩,
   ⟨strip333Box2, strip333Box2_checked⟩]

end Sharp.Step15.CountPlacement
