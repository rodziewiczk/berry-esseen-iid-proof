module

public import Step16.Cover.Strip283

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip283Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From0.certified 0 (by decide +kernel)⟩

def strip283Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(283/840), (71/210)⟩, ⟨0, (1/4)⟩, strip283From0.certified 1 (by decide +kernel)⟩

def strip283Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(283/840), (71/210)⟩, ⟨0, (1/16)⟩, strip283From0.certified 2 (by decide +kernel)⟩

def strip283Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(283/840), (27/80)⟩, ⟨(1/16), (1/8)⟩, strip283From0.certified 3 (by decide +kernel)⟩

def strip283Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(27/80), (71/210)⟩, ⟨(1/16), (1/8)⟩, strip283From0.certified 4 (by decide +kernel)⟩

def strip283Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(283/840), (1133/3360)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 5 (by decide +kernel)⟩

def strip283Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(283/840), (151/448)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 6 (by decide +kernel)⟩

def strip283Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(151/448), (1133/3360)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 7 (by decide +kernel)⟩

def strip283Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1133/3360), (27/80)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 8 (by decide +kernel)⟩

def strip283Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1133/3360), (2267/6720)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 9 (by decide +kernel)⟩

def strip283Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(2267/6720), (27/80)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 10 (by decide +kernel)⟩

def strip283Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(283/840), (1133/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip283From0.certified 11 (by decide +kernel)⟩

def strip283Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(1133/3360), (27/80)⟩, ⟨(-27/32), (-53/64)⟩, strip283From0.certified 12 (by decide +kernel)⟩

def strip283Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(1133/3360), (27/80)⟩, ⟨(-53/64), (-13/16)⟩, strip283From0.certified 13 (by decide +kernel)⟩

def strip283Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(27/80), (227/672)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 14 (by decide +kernel)⟩

def strip283Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(27/80), (2269/6720)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 15 (by decide +kernel)⟩

def strip283Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2269/6720), (227/672)⟩, ⟨(9/64), (5/32)⟩, strip283From16.certified 0 (by decide +kernel)⟩

def strip283Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(227/672), (71/210)⟩, ⟨(1/8), (9/64)⟩, strip283From16.certified 1 (by decide +kernel)⟩

def strip283Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(227/672), (757/2240)⟩, ⟨(9/64), (5/32)⟩, strip283From16.certified 2 (by decide +kernel)⟩

def strip283Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(757/2240), (71/210)⟩, ⟨(9/64), (5/32)⟩, strip283From16.certified 3 (by decide +kernel)⟩

def strip283Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(27/80), (227/672)⟩, ⟨(-27/32), (-53/64)⟩, strip283From16.certified 4 (by decide +kernel)⟩

def strip283Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(27/80), (227/672)⟩, ⟨(-53/64), (-13/16)⟩, strip283From16.certified 5 (by decide +kernel)⟩

def strip283Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(227/672), (757/2240)⟩, ⟨(-27/32), (-53/64)⟩, strip283From16.certified 6 (by decide +kernel)⟩

def strip283Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(757/2240), (71/210)⟩, ⟨(-27/32), (-53/64)⟩, strip283From16.certified 7 (by decide +kernel)⟩

def strip283Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(227/672), (71/210)⟩, ⟨(-53/64), (-13/16)⟩, strip283From16.certified 8 (by decide +kernel)⟩

def strip283Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(283/840), (71/210)⟩, ⟨(-13/16), (-3/4)⟩, strip283From16.certified 9 (by decide +kernel)⟩

def strip283Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(283/840), (71/210)⟩, ⟨(-3/4), (-1/2)⟩, strip283From16.certified 10 (by decide +kernel)⟩

def strip283Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From16.certified 11 (by decide +kernel)⟩

def strip283Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From16.certified 12 (by decide +kernel)⟩

def strip283Box0 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (12829/100000), (11499/12500), (19683/50000), (30533/50000), (12829/100000), (5073/50000), (87582700709/75000000000), ⟨(4726520319/10000000000), (4814612893/10000000000)⟩, ⟨(-367388666026151/500000000000000), (-44916122591457/125000000000000)⟩⟩,
   [⟨⟨(283/840), (71/210)⟩, [strip283Cell0, strip283Cell1]⟩]⟩

theorem strip283Box0_checked : strip283Box0.check 16 = true := by decide +kernel

def strip283Box1 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-3041/4000), (36937/100000)⟩, (15999/100000), (22503/25000), (41527/100000), (31753/50000), (15999/100000), (3141/25000), (87582700709/75000000000), ⟨(4726520319/10000000000), (2417572249/5000000000)⟩, ⟨(-7351837209209/20000000000000), (89297866161313/500000000000000)⟩⟩,
   [⟨⟨(283/840), (151/448)⟩, [strip283Cell2, strip283Cell3, strip283Cell5, strip283Cell6, strip283Cell11, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(151/448), (1133/3360)⟩, [strip283Cell2, strip283Cell3, strip283Cell5, strip283Cell7, strip283Cell11, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(1133/3360), (2267/6720)⟩, [strip283Cell2, strip283Cell3, strip283Cell8, strip283Cell9, strip283Cell12, strip283Cell13, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(2267/6720), (27/80)⟩, [strip283Cell2, strip283Cell3, strip283Cell8, strip283Cell10, strip283Cell12, strip283Cell13, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(27/80), (2269/6720)⟩, [strip283Cell2, strip283Cell4, strip283Cell14, strip283Cell15, strip283Cell20, strip283Cell21, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(2269/6720), (227/672)⟩, [strip283Cell2, strip283Cell4, strip283Cell14, strip283Cell16, strip283Cell20, strip283Cell21, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(227/672), (757/2240)⟩, [strip283Cell2, strip283Cell4, strip283Cell17, strip283Cell18, strip283Cell22, strip283Cell24, strip283Cell25, strip283Cell26, strip283Cell27]⟩,
    ⟨⟨(757/2240), (71/210)⟩, [strip283Cell2, strip283Cell4, strip283Cell17, strip283Cell19, strip283Cell23, strip283Cell24, strip283Cell25, strip283Cell26, strip283Cell27]⟩]⟩

theorem strip283Box1_checked : strip283Box1.check 16 = true := by decide +kernel

def strip283Box2 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(4617/12500), (112963/100000)⟩, (9767/100000), (93821/100000), (1127/3125), (57887/100000), (9767/100000), (3909/50000), (87582700709/75000000000), ⟨(4726520319/10000000000), (149834291/312500000)⟩, ⟨(21822344312823/125000000000000), (16925731014233/31250000000000)⟩⟩,
   [⟨⟨(283/840), (71/210)⟩, [strip283Cell28]⟩]⟩

theorem strip283Box2_checked : strip283Box2.check 16 = true := by decide +kernel

def strip283Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip283Box0, strip283Box0_checked⟩,
   ⟨strip283Box1, strip283Box1_checked⟩,
   ⟨strip283Box2, strip283Box2_checked⟩]

end Sharp.Step16.CountPlacement
