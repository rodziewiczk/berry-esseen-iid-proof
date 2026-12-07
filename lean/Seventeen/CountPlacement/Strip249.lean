module

public import Seventeen.Cover.Strip249

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip249Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(83/280), (25/84)⟩, ⟨(1/4), (1/2)⟩, strip249From0.certified 0 (by decide +kernel)⟩

def strip249Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 1 (by decide +kernel)⟩

def strip249Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 2 (by decide +kernel)⟩

def strip249Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/8)⟩, strip249From0.certified 3 (by decide +kernel)⟩

def strip249Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(83/280), (25/84)⟩, ⟨(1/8), (3/16)⟩, strip249From0.certified 4 (by decide +kernel)⟩

def strip249Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(83/280), (25/84)⟩, ⟨(-13/16), (-3/4)⟩, strip249From0.certified 5 (by decide +kernel)⟩

def strip249Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/2)⟩, strip249From0.certified 6 (by decide +kernel)⟩

def strip249Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 7 (by decide +kernel)⟩

def strip249Box0 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-163259/100000), (-15161/20000)⟩, (3903/25000), (22891/25000), (867/2000), (4293/6250), (3903/25000), (5207/50000), (123986245709332657361128529567987002303495895031433/98012361464007891116919576649557286343826000000000), ⟨(570852807/1250000000), (4671461009/10000000000)⟩, ⟨(-762658052868331/1000000000000000), (-8654699406927/25000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell0, strip249Cell1]⟩]⟩

theorem strip249Box0_checked : strip249Box0.check 17 = true := by decide +kernel

def strip249Box1 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-37903/50000), (35351/100000)⟩, (2357/12500), (44881/50000), (22807/50000), (439/625), (2357/12500), (3149/25000), (57426800368633868320654758476740359704206659315840917558421/45488501517096908630057449965925831780033484588752000000000), ⟨(570852807/1250000000), (4691840949/10000000000)⟩, ⟨(-177834847489947/500000000000000), (165861269388099/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell2, strip249Cell3, strip249Cell4, strip249Cell5]⟩]⟩

theorem strip249Box1_checked : strip249Box1.check 17 = true := by decide +kernel

def strip249Box2 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(707/2000), (127339/100000)⟩, (239/2000), (46739/50000), (19761/50000), (64909/100000), (239/2000), (1009/12500), (161115650472662883236522380233382595483325782437879/127024855109183669922723285594650517675968000000000), ⟨(570852807/1250000000), (1162086921/2500000000)⟩, ⟨(403592934549/2500000000000), (147978986433219/250000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell6, strip249Cell7]⟩]⟩

theorem strip249Box2_checked : strip249Box2.check 17 = true := by decide +kernel

def strip249Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip249Box0, strip249Box0_checked⟩,
   ⟨strip249Box1, strip249Box1_checked⟩,
   ⟨strip249Box2, strip249Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
