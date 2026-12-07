module

public import Step15.Cover.Strip314

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip314Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 0 (by decide +kernel)⟩

def strip314Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 1 (by decide +kernel)⟩

def strip314Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(157/420), (3/8)⟩, ⟨0, (1/4)⟩, strip314From0.certified 2 (by decide +kernel)⟩

def strip314Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(157/420), (3/8)⟩, ⟨(1/4), (1/2)⟩, strip314From0.certified 3 (by decide +kernel)⟩

def strip314Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 4 (by decide +kernel)⟩

def strip314Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 5 (by decide +kernel)⟩

def strip314Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 6 (by decide +kernel)⟩

def strip314Box0 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(-137031/100000), (-38197/50000)⟩, (8203/100000), (47047/50000), (35077/100000), (51849/100000), (8203/100000), (1487/20000), (87787622511/80000000000), ⟨(4838139763/10000000000), (612172957/1250000000)⟩, ⟨(-83886672470667/125000000000000), (-184802424527311/500000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell0, strip314Cell1]⟩]⟩

theorem strip314Box0_checked : strip314Box0.check 15 = true := by decide +kernel

def strip314Box1 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(-15279/20000), (20333/50000)⟩, (3077/25000), (18241/20000), (19131/50000), (7027/12500), (3077/25000), (11121/100000), (87787622511/80000000000), ⟨(4838139763/10000000000), (985048899/2000000000)⟩, ⟨(-15050562127821/40000000000000), (20028999263367/100000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell2, strip314Cell3, strip314Cell4]⟩]⟩

theorem strip314Box1_checked : strip314Box1.check 15 = true := by decide +kernel

def strip314Box2 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(8133/20000), (98951/100000)⟩, (697/10000), (94931/100000), (16779/50000), (50643/100000), (697/10000), (1591/25000), (87787622511/80000000000), ⟨(4838139763/10000000000), (4888984217/10000000000)⟩, ⟨(39348590692479/200000000000000), (483769877256367/1000000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell5, strip314Cell6]⟩]⟩

theorem strip314Box2_checked : strip314Box2.check 15 = true := by decide +kernel

def strip314Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip314Box0, strip314Box0_checked⟩,
   ⟨strip314Box1, strip314Box1_checked⟩,
   ⟨strip314Box2, strip314Box2_checked⟩]

end Sharp.Step15.CountPlacement
