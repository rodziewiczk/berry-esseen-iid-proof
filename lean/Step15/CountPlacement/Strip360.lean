module

public import Step15.Cover.Strip360

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip360Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 0 (by decide +kernel)⟩

def strip360Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 1 (by decide +kernel)⟩

def strip360Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 2 (by decide +kernel)⟩

def strip360Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 3 (by decide +kernel)⟩

def strip360Box0 : CountCover :=
  ⟨⟨⟨(3/7), (361/840)⟩, ⟨(-51861/50000), (10427/25000)⟩, (5469/100000), (47951/50000), (1019/3125), (10483/25000), (161/3125), (5469/100000), (2883850060979/2800000000000), ⟨(4948716593/10000000000), (1246777371/2500000000)⟩, ⟨(-64659121237431/125000000000000), (13000147647417/62500000000000)⟩⟩,
   [⟨⟨(3/7), (361/840)⟩, [strip360Cell0, strip360Cell1, strip360Cell2]⟩]⟩

theorem strip360Box0_checked : strip360Box0.check 15 = true := by decide +kernel

def strip360Box1 : CountCover :=
  ⟨⟨⟨(3/7), (361/840)⟩, ⟨(41707/100000), (75529/100000)⟩, (1519/50000), (48837/50000), (30469/100000), (1959/5000), (719/25000), (1519/50000), (2883850060979/2800000000000), ⟨(4948716593/10000000000), (497083437/1000000000)⟩, ⟨(206396122944251/1000000000000000), (37544214913173/100000000000000)⟩⟩,
   [⟨⟨(3/7), (361/840)⟩, [strip360Cell3]⟩]⟩

theorem strip360Box1_checked : strip360Box1.check 15 = true := by decide +kernel

def strip360Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip360Box0, strip360Box0_checked⟩,
   ⟨strip360Box1, strip360Box1_checked⟩]

end Sharp.Step15.CountPlacement
