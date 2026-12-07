module

public import Step15.Cover.Strip359

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip359Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 0 (by decide +kernel)⟩

def strip359Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 1 (by decide +kernel)⟩

def strip359Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 2 (by decide +kernel)⟩

def strip359Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 3 (by decide +kernel)⟩

def strip359Box0 : CountCover :=
  ⟨⟨⟨(359/840), (3/7)⟩, ⟨(-52333/50000), (10427/25000)⟩, (2789/50000), (47909/50000), (16337/50000), (42227/100000), (659/12500), (2789/50000), (72168783643/70000000000), ⟨(2473491833/5000000000), (4986147069/10000000000)⟩, ⟨(-260940034561977/500000000000000), (51990555488463/250000000000000)⟩⟩,
   [⟨⟨(359/840), (3/7)⟩, [strip359Cell0, strip359Cell1, strip359Cell2]⟩]⟩

theorem strip359Box0_checked : strip359Box0.check 15 = true := by decide +kernel

def strip359Box1 : CountCover :=
  ⟨⟨⟨(359/840), (3/7)⟩, ⟨(41707/100000), (7603/10000)⟩, (3117/100000), (6101/6250), (30529/100000), (39461/100000), (1477/50000), (3117/100000), (72168783643/70000000000), ⟨(2473491833/5000000000), (4969667587/10000000000)⟩, ⟨(103161923878931/500000000000000), (37784382663961/100000000000000)⟩⟩,
   [⟨⟨(359/840), (3/7)⟩, [strip359Cell3]⟩]⟩

theorem strip359Box1_checked : strip359Box1.check 15 = true := by decide +kernel

def strip359Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip359Box0, strip359Box0_checked⟩,
   ⟨strip359Box1, strip359Box1_checked⟩]

end Sharp.Step15.CountPlacement
