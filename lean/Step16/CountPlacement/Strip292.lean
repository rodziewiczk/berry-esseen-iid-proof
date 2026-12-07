module

public import Step16.Cover.Strip292

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 0 (by decide +kernel)⟩

def strip292Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(73/210), (293/840)⟩, ⟨0, (1/2)⟩, strip292From0.certified 1 (by decide +kernel)⟩

def strip292Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(73/210), (293/840)⟩, ⟨(3/16), (1/4)⟩, strip292From0.certified 2 (by decide +kernel)⟩

def strip292Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(73/210), (293/840)⟩, ⟨(-3/4), (-1/2)⟩, strip292From0.certified 3 (by decide +kernel)⟩

def strip292Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 4 (by decide +kernel)⟩

def strip292Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 5 (by decide +kernel)⟩

def strip292Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(73/210), (293/840)⟩, ⟨0, (1/2)⟩, strip292From0.certified 6 (by decide +kernel)⟩

def strip292Box0 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-74367/50000), (-9503/12500)⟩, (713/6250), (18541/20000), (4711/12500), (58079/100000), (713/6250), (9421/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4840159501/10000000000)⟩, ⟨(-359948141610867/500000000000000), (-45254643513053/125000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell0, strip292Cell1]⟩]⟩

theorem strip292Box0_checked : strip292Box0.check 16 = true := by decide +kernel

def strip292Box1 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-3041/4000), (36937/100000)⟩, (14381/100000), (4541/5000), (39687/100000), (15131/25000), (14381/100000), (11799/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (303707279/625000000)⟩, ⟨(-923573835439/2500000000000), (11218035764423/62500000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell2, strip292Cell3, strip292Cell4]⟩]⟩

theorem strip292Box1_checked : strip292Box1.check 16 = true := by decide +kernel

def strip292Box2 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(4617/12500), (21579/20000)⟩, (2201/25000), (94289/100000), (34849/100000), (55333/100000), (2201/25000), (7351/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (4823317737/10000000000)⟩, ⟨(21986813543067/125000000000000), (104082373446723/200000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell5, strip292Cell6]⟩]⟩

theorem strip292Box2_checked : strip292Box2.check 16 = true := by decide +kernel

def strip292Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip292Box0, strip292Box0_checked⟩,
   ⟨strip292Box1, strip292Box1_checked⟩,
   ⟨strip292Box2, strip292Box2_checked⟩]

end Sharp.Step16.CountPlacement
