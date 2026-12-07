module

public import Eighteen.Cover.Strip230

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip230Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/4)⟩, strip230From0.certified 0 (by decide +kernel)⟩

def strip230Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(23/84), (11/40)⟩, ⟨(1/4), (1/2)⟩, strip230From0.certified 1 (by decide +kernel)⟩

def strip230Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 2 (by decide +kernel)⟩

def strip230Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-3/8)⟩, strip230From0.certified 3 (by decide +kernel)⟩

def strip230Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(23/84), (11/40)⟩, ⟨(-3/8), (-5/16)⟩, strip230From0.certified 4 (by decide +kernel)⟩

def strip230Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(23/84), (11/40)⟩, ⟨(-5/16), (-1/4)⟩, strip230From0.certified 5 (by decide +kernel)⟩

def strip230Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 6 (by decide +kernel)⟩

def strip230Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(23/84), (11/40)⟩, ⟨0, (1/8)⟩, strip230From0.certified 7 (by decide +kernel)⟩

def strip230Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(23/84), (11/40)⟩, ⟨0, (1/2)⟩, strip230From0.certified 8 (by decide +kernel)⟩

def strip230Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 9 (by decide +kernel)⟩

def strip230Box0 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-166273/100000), (-15291/20000)⟩, (7071/50000), (93093/100000), (10803/25000), (69729/100000), (7071/50000), (4287/50000), (6519371158962712281522141146727682079023150973009/4891818441284876675763980427800387147800000000000), ⟨(1114781/2500000), (142258453/312500000)⟩, ⟨(-23653739755669/31250000000000), (-17046116271/50000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell0, strip230Cell1, strip230Cell2]⟩]⟩

theorem strip230Box0_checked : strip230Box0.check 18 = true := by decide +kernel

def strip230Box1 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-9557/12500), (31997/100000)⟩, (12137/50000), (22011/25000), (51627/100000), (4773/6250), (12137/50000), (14507/100000), (2554941435988608057375757312943388381537132406625601251503/1940546000953222944724234630218501984428367769500000000000), ⟨(1114781/2500000), (2306840673/5000000000)⟩, ⟨(-22046476311861/62500000000000), (73811981013981/500000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell3, strip230Cell4, strip230Cell5, strip230Cell6, strip230Cell7]⟩]⟩

theorem strip230Box1_checked : strip230Box1.check 18 = true := by decide +kernel

def strip230Box2 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(7999/25000), (65653/50000)⟩, (2329/20000), (94263/100000), (4047/10000), (4191/6250), (2329/20000), (7117/100000), (535534201253321235969760031240412453087581486873371/400832211148319904815648322777257571770400000000000), ⟨(1114781/2500000), (907401663/2000000000)⟩, ⟨(8917133219/62500000000), (59573641380939/100000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell8, strip230Cell9]⟩]⟩

theorem strip230Box2_checked : strip230Box2.check 18 = true := by decide +kernel

def strip230Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip230Box0, strip230Box0_checked⟩,
   ⟨strip230Box1, strip230Box1_checked⟩,
   ⟨strip230Box2, strip230Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
