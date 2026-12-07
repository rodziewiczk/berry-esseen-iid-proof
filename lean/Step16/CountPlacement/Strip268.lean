module

public import Step16.Cover.Strip268

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip268Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(67/210), (269/840)⟩, ⟨(1/4), (1/2)⟩, strip268From0.certified 0 (by decide +kernel)⟩

def strip268Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From0.certified 1 (by decide +kernel)⟩

def strip268Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(67/210), (1279456323696717/4000000000000000)⟩, ⟨(-1/2), (-1/4)⟩, strip268From0.certified 2 (by decide +kernel)⟩

def strip268Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/4), 0⟩, strip268From0.certified 3 (by decide +kernel)⟩

def strip268Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(67/210), (179/560)⟩, ⟨0, (1/16)⟩, strip268From0.certified 4 (by decide +kernel)⟩

def strip268Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(179/560), (269/840)⟩, ⟨0, (1/16)⟩, strip268From0.certified 5 (by decide +kernel)⟩

def strip268Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(67/210), (179/560)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 6 (by decide +kernel)⟩

def strip268Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(179/560), (269/840)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 7 (by decide +kernel)⟩

def strip268Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(67/210), (179/560)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 8 (by decide +kernel)⟩

def strip268Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(179/560), (269/840)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 9 (by decide +kernel)⟩

def strip268Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(67/210), (179/560)⟩, ⟨(-13/16), (-3/4)⟩, strip268From0.certified 10 (by decide +kernel)⟩

def strip268Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(179/560), (269/840)⟩, ⟨(-13/16), (-3/4)⟩, strip268From0.certified 11 (by decide +kernel)⟩

def strip268Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(67/210), (269/840)⟩, ⟨(-3/4), (-1/2)⟩, strip268From0.certified 12 (by decide +kernel)⟩

def strip268Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(67/210), (269/840)⟩, ⟨0, (1/2)⟩, strip268From0.certified 13 (by decide +kernel)⟩

def strip268Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From0.certified 14 (by decide +kernel)⟩

def strip268Box0 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-39881/25000), (-3839/5000)⟩, (15521/100000), (90683/100000), (42801/100000), (13293/20000), (15521/100000), (5679/50000), (95568683650000493576958037504270562309963510284466389310892497641/78974898085747197288038589400109191705553664165307964400000000000), ⟨(4661075367/10000000000), (149015743/312500000)⟩, ⟨(-5942896846583/7812500000000), (-17893868333913/50000000000000)⟩⟩,
   [⟨⟨(67/210), (269/840)⟩, [strip268Cell0, strip268Cell1]⟩]⟩

theorem strip268Box0_checked : strip268Box0.check 16 = true := by decide +kernel

def strip268Box1 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-76781/100000), (36433/100000)⟩, (18897/100000), (44293/50000), (4527/10000), (2148/3125), (18897/100000), (13867/100000), (8935683973672721187113278603940730027390844240197651801132853427/7392985676861099406167530480167813004317073530165526800000000000), ⟨(4661075367/10000000000), (1197644257/2500000000)⟩, ⟨(-91956323696717/250000000000000), (43633773215281/250000000000000)⟩⟩,
   [⟨⟨(67/210), (179/560)⟩, [strip268Cell2, strip268Cell3, strip268Cell4, strip268Cell6, strip268Cell8, strip268Cell10, strip268Cell12]⟩,
    ⟨⟨(179/560), (1279456323696717/4000000000000000)⟩, [strip268Cell2, strip268Cell3, strip268Cell5, strip268Cell7, strip268Cell9, strip268Cell11, strip268Cell12]⟩,
    ⟨⟨(1279456323696717/4000000000000000), (269/840)⟩, [strip268Cell3, strip268Cell5, strip268Cell7, strip268Cell9, strip268Cell11, strip268Cell12]⟩]⟩

theorem strip268Box1_checked : strip268Box1.check 16 = true := by decide +kernel

def strip268Box2 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(2277/6250), (30761/25000)⟩, (11823/100000), (92841/100000), (38861/100000), (62479/100000), (11823/100000), (1751/20000), (242034917953/200000000000), ⟨(4661075367/10000000000), (2372103669/5000000000)⟩, ⟨(10613268610659/62500000000000), (72968280962109/125000000000000)⟩⟩,
   [⟨⟨(67/210), (269/840)⟩, [strip268Cell13, strip268Cell14]⟩]⟩

theorem strip268Box2_checked : strip268Box2.check 16 = true := by decide +kernel

def strip268Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip268Box0, strip268Box0_checked⟩,
   ⟨strip268Box1, strip268Box1_checked⟩,
   ⟨strip268Box2, strip268Box2_checked⟩]

end Sharp.Step16.CountPlacement
