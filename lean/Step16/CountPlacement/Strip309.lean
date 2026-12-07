module

public import Step16.Cover.Strip309

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip309Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(103/280), (31/84)⟩, ⟨0, (1/4)⟩, strip309From0.certified 0 (by decide +kernel)⟩

def strip309Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(103/280), (31/84)⟩, ⟨(1/4), (1/2)⟩, strip309From0.certified 1 (by decide +kernel)⟩

def strip309Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 2 (by decide +kernel)⟩

def strip309Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 3 (by decide +kernel)⟩

def strip309Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(103/280), (31/84)⟩, ⟨0, (1/4)⟩, strip309From0.certified 4 (by decide +kernel)⟩

def strip309Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(103/280), (31/84)⟩, ⟨(1/4), (1/2)⟩, strip309From0.certified 5 (by decide +kernel)⟩

def strip309Cell6 : CountRectangle :=
  ⟨6, 7, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 6 (by decide +kernel)⟩

def strip309Box0 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(-152837/100000), (18781/50000)⟩, (2497/20000), (45887/50000), (38449/100000), (56409/100000), (2497/20000), (551/5000), (93008484613/84000000000), ⟨(1205555539/2500000000), (4905655909/10000000000)⟩, ⟨(-749765732163833/1000000000000000), (92133123626929/500000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell0, strip309Cell1, strip309Cell2, strip309Cell3]⟩]⟩

theorem strip309Box0_checked : strip309Box0.check 16 = true := by decide +kernel

def strip309Box1 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(37561/100000), (136547/100000)⟩, (13147/100000), (45871/50000), (43053/100000), (15489/25000), (13147/100000), (11687/100000), (93008484613/84000000000), ⟨(1205555539/2500000000), (4909871169/10000000000)⟩, ⟨(45281871600379/250000000000000), (670428178513443/1000000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell4, strip309Cell5, strip309Cell6]⟩]⟩

theorem strip309Box1_checked : strip309Box1.check 16 = true := by decide +kernel

def strip309Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip309Box0, strip309Box0_checked⟩,
   ⟨strip309Box1, strip309Box1_checked⟩]

end Sharp.Step16.CountPlacement
