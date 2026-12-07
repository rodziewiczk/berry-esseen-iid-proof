module

public import Step16.Cover.Strip299

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip299Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 0 (by decide +kernel)⟩

def strip299Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(299/840), (5/14)⟩, ⟨0, (1/8)⟩, strip299From0.certified 1 (by decide +kernel)⟩

def strip299Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(299/840), (5/14)⟩, ⟨(1/8), (1/4)⟩, strip299From0.certified 2 (by decide +kernel)⟩

def strip299Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(299/840), (5/14)⟩, ⟨(1/4), (1/2)⟩, strip299From0.certified 3 (by decide +kernel)⟩

def strip299Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(299/840), (5/14)⟩, ⟨(-3/4), (-1/2)⟩, strip299From0.certified 4 (by decide +kernel)⟩

def strip299Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 5 (by decide +kernel)⟩

def strip299Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 6 (by decide +kernel)⟩

def strip299Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(299/840), (5/14)⟩, ⟨0, (1/2)⟩, strip299From0.certified 7 (by decide +kernel)⟩

def strip299Box0 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-163567/100000), (-75421/100000)⟩, (13261/100000), (91539/100000), (8023/20000), (59707/100000), (13261/100000), (701/6250), (5643409657/5000000000), ⟨(4788008807/10000000000), (243864697/500000000)⟩, ⟨(-39888216894199/50000000000000), (-361116412232747/1000000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell0, strip299Cell1, strip299Cell2, strip299Cell3]⟩]⟩

theorem strip299Box0_checked : strip299Box0.check 16 = true := by decide +kernel

def strip299Box1 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-37711/50000), (37339/100000)⟩, (15367/100000), (9011/10000), (40771/100000), (1903/3125), (15367/100000), (3243/25000), (5643409657/5000000000), ⟨(4788008807/10000000000), (305673061/625000000)⟩, ⟨(-11527236803371/31250000000000), (11413526424679/62500000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell4, strip299Cell5]⟩]⟩

theorem strip299Box1_checked : strip299Box1.check 16 = true := by decide +kernel

def strip299Box2 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(18669/50000), (5203/5000)⟩, (8067/100000), (94667/100000), (33973/100000), (2673/5000), (8067/100000), (6949/100000), (5643409657/5000000000), ⟨(4788008807/10000000000), (484390041/1000000000)⟩, ⟨(89387336417883/500000000000000), (2520281383323/5000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell6, strip299Cell7]⟩]⟩

theorem strip299Box2_checked : strip299Box2.check 16 = true := by decide +kernel

def strip299Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip299Box0, strip299Box0_checked⟩,
   ⟨strip299Box1, strip299Box1_checked⟩,
   ⟨strip299Box2, strip299Box2_checked⟩]

end Sharp.Step16.CountPlacement
