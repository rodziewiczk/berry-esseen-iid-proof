module

public import Seventeen.Cover.Strip230

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip230Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 0 (by decide +kernel)⟩

def strip230Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/8)⟩, strip230From0.certified 1 (by decide +kernel)⟩

def strip230Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(23/84), (461/1680)⟩, ⟨(1/8), (3/16)⟩, strip230From0.certified 2 (by decide +kernel)⟩

def strip230Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(461/1680), (11/40)⟩, ⟨(1/8), (3/16)⟩, strip230From0.certified 3 (by decide +kernel)⟩

def strip230Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(23/84), (461/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip230From0.certified 4 (by decide +kernel)⟩

def strip230Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(461/1680), (11/40)⟩, ⟨(-13/16), (-3/4)⟩, strip230From0.certified 5 (by decide +kernel)⟩

def strip230Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From0.certified 6 (by decide +kernel)⟩

def strip230Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(23/84), (2448204648569963/8925000000000000)⟩, ⟨(-3/4), (-11/16)⟩, strip230From0.certified 7 (by decide +kernel)⟩

def strip230Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(2448204648569963/8925000000000000), (58396649931903/212500000000000)⟩, ⟨(-3/4), (-11/16)⟩, strip230From0.certified 8 (by decide +kernel)⟩

def strip230Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(23/84), (11/40)⟩, ⟨(-11/16), (-5/8)⟩, strip230From0.certified 9 (by decide +kernel)⟩

def strip230Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(23/84), (11/40)⟩, ⟨(-5/8), (-1/2)⟩, strip230From0.certified 10 (by decide +kernel)⟩

def strip230Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-1/4)⟩, strip230From0.certified 11 (by decide +kernel)⟩

def strip230Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 12 (by decide +kernel)⟩

def strip230Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 13 (by decide +kernel)⟩

def strip230Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(23/84), (11/40)⟩, ⟨0, (1/2)⟩, strip230From0.certified 14 (by decide +kernel)⟩

def strip230Box0 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-42633/25000), (-38947/50000)⟩, (18871/100000), (45129/50000), (24451/50000), (4719/6250), (18871/100000), (11357/100000), (205327295309052928060207129080212788849085125728396083192073/155081686833075343121596078591695264231406111044200000000000), ⟨(1114781/2500000), (2293880927/5000000000)⟩, ⟨(-97795025560791/125000000000000), (-43417375607/125000000000)⟩⟩,
   [⟨⟨(23/84), (461/1680)⟩, [strip230Cell0, strip230Cell1, strip230Cell2, strip230Cell4, strip230Cell6]⟩,
    ⟨⟨(461/1680), (11/40)⟩, [strip230Cell0, strip230Cell1, strip230Cell3, strip230Cell5, strip230Cell6]⟩]⟩

theorem strip230Box0_checked : strip230Box0.check 17 = true := by decide +kernel

def strip230Box1 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-15579/20000), (33959/100000)⟩, (11311/50000), (22037/25000), (51799/100000), (76977/100000), (11311/50000), (13809/100000), (12666974950938898299306308658151263551196450687360410577099/9600515315561812564581498048808853019406139158400000000000), ⟨(1114781/2500000), (288234157/625000000)⟩, ⟨(-4490399931903/12500000000000), (9788143737563/62500000000000)⟩⟩,
   [⟨⟨(23/84), (2448204648569963/8925000000000000)⟩, [strip230Cell7, strip230Cell9, strip230Cell10, strip230Cell11, strip230Cell12]⟩,
    ⟨⟨(2448204648569963/8925000000000000), (58396649931903/212500000000000)⟩, [strip230Cell8, strip230Cell9, strip230Cell10, strip230Cell11, strip230Cell12]⟩,
    ⟨⟨(58396649931903/212500000000000), (11/40)⟩, [strip230Cell9, strip230Cell10, strip230Cell11, strip230Cell12]⟩]⟩

theorem strip230Box1_checked : strip230Box1.check 17 = true := by decide +kernel

def strip230Box2 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(16979/50000), (36453/25000)⟩, (16251/100000), (5727/6250), (2309/5000), (72547/100000), (16251/100000), (9761/100000), (12966191620000898164360958239964911190570941853/9764349996935476118162490883797155393750000000), ⟨(1114781/2500000), (1142733597/2500000000)⟩, ⟨(18927866599/125000000000), (41656067811441/62500000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell13, strip230Cell14]⟩]⟩

theorem strip230Box2_checked : strip230Box2.check 17 = true := by decide +kernel

def strip230Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip230Box0, strip230Box0_checked⟩,
   ⟨strip230Box1, strip230Box1_checked⟩,
   ⟨strip230Box2, strip230Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
