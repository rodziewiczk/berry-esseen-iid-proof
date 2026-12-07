module

public import Seventeen.Cover.Strip238

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From0.certified 0 (by decide +kernel)⟩

def strip238Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(17/60), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From0.certified 1 (by decide +kernel)⟩

def strip238Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(17/60), (239/840)⟩, ⟨(-13/16), (-3/4)⟩, strip238From0.certified 2 (by decide +kernel)⟩

def strip238Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From0.certified 3 (by decide +kernel)⟩

def strip238Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From0.certified 4 (by decide +kernel)⟩

def strip238Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), (-1/4)⟩, strip238From0.certified 5 (by decide +kernel)⟩

def strip238Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From0.certified 6 (by decide +kernel)⟩

def strip238Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 7 (by decide +kernel)⟩

def strip238Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(17/60), (239/840)⟩, ⟨0, (1/2)⟩, strip238From0.certified 8 (by decide +kernel)⟩

def strip238Box0 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-16789/10000), (-15357/20000)⟩, (8769/50000), (45387/50000), (9313/20000), (14527/20000), (8769/50000), (2761/25000), (339915223251524159640629187594316819336110409148254382648471677/261755884005436797358564637349022576996121783894738100000000000), ⟨(4506168611/10000000000), (4624786287/10000000000)⟩, ⟨(-77645536972443/100000000000000), (-69201231359127/200000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell0, strip238Cell1, strip238Cell2, strip238Cell3]⟩]⟩

theorem strip238Box0_checked : strip238Box0.check 17 = true := by decide +kernel

def strip238Box1 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-38393/50000), (17349/50000)⟩, (5183/25000), (11123/12500), (48829/100000), (18459/25000), (5183/25000), (1649/12500), (265874012090302863578582441691644527471968030890481401151696713/205205577881806636223370670928344395658824816347486400000000000), ⟨(4506168611/10000000000), (2322527209/5000000000)⟩, ⟨(-89168787135137/250000000000000), (40293524548941/250000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell4, strip238Cell5, strip238Cell6]⟩]⟩

theorem strip238Box1_checked : strip238Box1.check 17 = true := by decide +kernel

def strip238Box2 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(34697/100000), (68593/50000)⟩, (13887/100000), (46339/50000), (21359/50000), (68709/100000), (13887/100000), (4391/50000), (11761789910407666916138052235876709833957019474049771/9025779898858293317684724682034167729028800000000000), ⟨(4506168611/10000000000), (1150377207/2500000000)⟩, ⟨(156350532295867/1000000000000000), (78907823759751/125000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell7, strip238Cell8]⟩]⟩

theorem strip238Box2_checked : strip238Box2.check 17 = true := by decide +kernel

def strip238Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip238Box0, strip238Box0_checked⟩,
   ⟨strip238Box1, strip238Box1_checked⟩,
   ⟨strip238Box2, strip238Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
