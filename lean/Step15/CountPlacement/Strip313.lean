module

public import Step15.Cover.Strip313

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip313Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 0 (by decide +kernel)⟩

def strip313Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 1 (by decide +kernel)⟩

def strip313Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(313/840), (157/420)⟩, ⟨0, (1/4)⟩, strip313From0.certified 2 (by decide +kernel)⟩

def strip313Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(313/840), (157/420)⟩, ⟨(1/4), (1/2)⟩, strip313From0.certified 3 (by decide +kernel)⟩

def strip313Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 4 (by decide +kernel)⟩

def strip313Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 5 (by decide +kernel)⟩

def strip313Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 6 (by decide +kernel)⟩

def strip313Box0 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(-8651/6250), (-38197/50000)⟩, (1691/20000), (23483/25000), (35309/100000), (52271/100000), (1691/20000), (477/6250), (923397013619/840000000000), ⟨(2417509529/5000000000), (2448022827/5000000000)⟩, ⟨(-21177845476377/31250000000000), (-92341611479213/250000000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell0, strip313Cell1]⟩]⟩

theorem strip313Box0_checked : strip313Box0.check 15 = true := by decide +kernel

def strip313Box1 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(-15279/20000), (20333/50000)⟩, (12439/100000), (45567/50000), (38403/100000), (7069/12500), (12439/100000), (11187/100000), (923397013619/840000000000), ⟨(2417509529/5000000000), (307693429/625000000)⟩, ⟨(-4701247901691/12500000000000), (6256330491857/31250000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell2, strip313Cell3, strip313Cell4]⟩]⟩

theorem strip313Box1_checked : strip313Box1.check 15 = true := by decide +kernel

def strip313Box2 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(8133/20000), (99491/100000)⟩, (7071/100000), (94871/100000), (6723/20000), (50869/100000), (7071/100000), (1607/25000), (923397013619/840000000000), ⟨(2417509529/5000000000), (4886613999/10000000000)⟩, ⟨(19661604999357/100000000000000), (486174113374509/1000000000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell5, strip313Cell6]⟩]⟩

theorem strip313Box2_checked : strip313Box2.check 15 = true := by decide +kernel

def strip313Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip313Box0, strip313Box0_checked⟩,
   ⟨strip313Box1, strip313Box1_checked⟩,
   ⟨strip313Box2, strip313Box2_checked⟩]

end Sharp.Step15.CountPlacement
