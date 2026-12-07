module

public import Step15.Cover.Strip332

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip332Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 0 (by decide +kernel)⟩

def strip332Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 1 (by decide +kernel)⟩

def strip332Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 2 (by decide +kernel)⟩

def strip332Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 3 (by decide +kernel)⟩

def strip332Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 4 (by decide +kernel)⟩

def strip332Box0 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(-118747/100000), (-15209/20000)⟩, (5197/100000), (96087/100000), (32423/100000), (23257/50000), (5197/100000), (1013/20000), (373110357497/350000000000), ⟨(2444508863/5000000000), (1231710259/2500000000)⟩, ⟨(-146261898125473/250000000000000), (-37178535297367/100000000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell0, strip332Cell1]⟩]⟩

theorem strip332Box0_checked : strip332Box0.check 15 = true := by decide +kernel

def strip332Box1 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(-38023/50000), (40899/100000)⟩, (5257/50000), (4619/5000), (18863/50000), (1061/2000), (5257/50000), (5111/50000), (373110357497/350000000000), ⟨(2444508863/5000000000), (198507347/400000000)⟩, ⟨(-7547844854981/20000000000000), (8118751984953/40000000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell2, strip332Cell3]⟩]⟩

theorem strip332Box1_checked : strip332Box1.check 15 = true := by decide +kernel

def strip332Box2 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(20449/50000), (89529/100000)⟩, (21/400), (9601/10000), (32013/100000), (463/1000), (21/400), (1283/25000), (373110357497/350000000000), ⟨(2444508863/5000000000), (4927199603/10000000000)⟩, ⟨(49987761739487/250000000000000), (441127253256987/1000000000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell4]⟩]⟩

theorem strip332Box2_checked : strip332Box2.check 15 = true := by decide +kernel

def strip332Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip332Box0, strip332Box0_checked⟩,
   ⟨strip332Box1, strip332Box1_checked⟩,
   ⟨strip332Box2, strip332Box2_checked⟩]

end Sharp.Step15.CountPlacement
