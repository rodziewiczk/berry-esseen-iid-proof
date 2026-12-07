module

public import Step15.Cover.Strip315

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip315Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 0 (by decide +kernel)⟩

def strip315Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 1 (by decide +kernel)⟩

def strip315Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(3/8), (375092689593939/1000000000000000)⟩, ⟨0, (1/4)⟩, strip315From0.certified 2 (by decide +kernel)⟩

def strip315Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(3/8), (79/210)⟩, ⟨(1/4), (1/2)⟩, strip315From0.certified 3 (by decide +kernel)⟩

def strip315Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 4 (by decide +kernel)⟩

def strip315Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 5 (by decide +kernel)⟩

def strip315Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 6 (by decide +kernel)⟩

def strip315Box0 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(-27141/20000), (-38197/50000)⟩, (1593/20000), (94247/100000), (34827/100000), (3217/6250), (1593/20000), (7257/100000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (612348453/1250000000)⟩, ⟨(-16619749362873/25000000000000), (-92460215532427/250000000000000)⟩⟩,
   [⟨⟨(3/8), (79/210)⟩, [strip315Cell0, strip315Cell1]⟩]⟩

theorem strip315Box0_checked : strip315Box0.check 15 = true := by decide +kernel

def strip315Box1 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(-15279/20000), (20333/50000)⟩, (3027/25000), (91329/100000), (38099/100000), (27933/50000), (3027/25000), (5493/50000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (4926897623/10000000000)⟩, ⟨(-75278068781817/200000000000000), (100178609368459/500000000000000)⟩⟩,
   [⟨⟨(3/8), (375092689593939/1000000000000000)⟩, [strip315Cell2, strip315Cell3, strip315Cell4]⟩,
    ⟨⟨(375092689593939/1000000000000000), (79/210)⟩, [strip315Cell3, strip315Cell4]⟩]⟩

theorem strip315Box1_checked : strip315Box1.check 15 = true := by decide +kernel

def strip315Box2 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(8133/20000), (98467/100000)⟩, (3439/50000), (47493/50000), (33471/100000), (50431/100000), (3439/50000), (6311/100000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (1222846411/2500000000)⟩, ⟨(19686858468603/100000000000000), (120410017551937/250000000000000)⟩⟩,
   [⟨⟨(3/8), (79/210)⟩, [strip315Cell5, strip315Cell6]⟩]⟩

theorem strip315Box2_checked : strip315Box2.check 15 = true := by decide +kernel

def strip315Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip315Box0, strip315Box0_checked⟩,
   ⟨strip315Box1, strip315Box1_checked⟩,
   ⟨strip315Box2, strip315Box2_checked⟩]

end Sharp.Step15.CountPlacement
