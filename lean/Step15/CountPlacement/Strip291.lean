module

public import Step15.Cover.Strip291

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip291Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(97/280), (73/210)⟩, ⟨(1/4), (1/2)⟩, strip291From0.certified 0 (by decide +kernel)⟩

def strip291Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 1 (by decide +kernel)⟩

def strip291Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 2 (by decide +kernel)⟩

def strip291Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(97/280), (73/210)⟩, ⟨0, (1/8)⟩, strip291From0.certified 3 (by decide +kernel)⟩

def strip291Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(97/280), (583/1680)⟩, ⟨(1/8), (3/16)⟩, strip291From0.certified 4 (by decide +kernel)⟩

def strip291Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(583/1680), (73/210)⟩, ⟨(1/8), (3/16)⟩, strip291From0.certified 5 (by decide +kernel)⟩

def strip291Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(97/280), (73/210)⟩, ⟨(3/16), (1/4)⟩, strip291From0.certified 6 (by decide +kernel)⟩

def strip291Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(97/280), (73/210)⟩, ⟨(1/4), (1/2)⟩, strip291From0.certified 7 (by decide +kernel)⟩

def strip291Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 8 (by decide +kernel)⟩

def strip291Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(97/280), (73/210)⟩, ⟨0, (1/8)⟩, strip291From0.certified 9 (by decide +kernel)⟩

def strip291Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(97/280), (583/1680)⟩, ⟨(1/8), (5/32)⟩, strip291From0.certified 10 (by decide +kernel)⟩

def strip291Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(97/280), (583/1680)⟩, ⟨(5/32), (3/16)⟩, strip291From0.certified 11 (by decide +kernel)⟩

def strip291Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(583/1680), (73/210)⟩, ⟨(1/8), (5/32)⟩, strip291From0.certified 12 (by decide +kernel)⟩

def strip291Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(583/1680), (73/210)⟩, ⟨(5/32), (3/16)⟩, strip291From0.certified 13 (by decide +kernel)⟩

def strip291Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(97/280), (73/210)⟩, ⟨(-13/16), (-3/4)⟩, strip291From0.certified 14 (by decide +kernel)⟩

def strip291Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(97/280), (73/210)⟩, ⟨(1/4), (1/2)⟩, strip291From0.certified 15 (by decide +kernel)⟩

def strip291Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(97/280), (73/210)⟩, ⟨0, (1/2)⟩, strip291From16.certified 0 (by decide +kernel)⟩

def strip291Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From16.certified 1 (by decide +kernel)⟩

def strip291Box0 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-154407/100000), (-7727/10000)⟩, (3507/25000), (22633/25000), (41263/100000), (62331/100000), (3507/25000), (2287/20000), (1204839759479/1050000000000), ⟨(47583171/100000000), (2429670993/5000000000)⟩, ⟨(-375158209016151/500000000000000), (-367675162317/1000000000000)⟩⟩,
   [⟨⟨(97/280), (73/210)⟩, [strip291Cell0, strip291Cell1]⟩]⟩

theorem strip291Box0_checked : strip291Box0.check 15 = true := by decide +kernel

def strip291Box1 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-77271/100000), (20041/50000)⟩, (14769/100000), (22491/25000), (1298/3125), (12591/20000), (14769/100000), (12427/100000), (1204839759479/1050000000000), ⟨(47583171/100000000), (4864422323/10000000000)⟩, ⟨(-375878777320533/1000000000000000), (97487887775243/500000000000000)⟩⟩,
   [⟨⟨(97/280), (583/1680)⟩, [strip291Cell2, strip291Cell3, strip291Cell4, strip291Cell6, strip291Cell7]⟩,
    ⟨⟨(583/1680), (73/210)⟩, [strip291Cell2, strip291Cell3, strip291Cell5, strip291Cell6, strip291Cell7]⟩]⟩

theorem strip291Box1_checked : strip291Box1.check 15 = true := by decide +kernel

def strip291Box2 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-77271/100000), (20041/50000)⟩, (3059/20000), (22427/25000), (41651/100000), (62953/100000), (3059/20000), (3097/25000), (1204839759479/1050000000000), ⟨(47583171/100000000), (4868025391/10000000000)⟩, ⟨(-376157189987961/1000000000000000), (97560096861031/500000000000000)⟩⟩,
   [⟨⟨(97/280), (583/1680)⟩, [strip291Cell8, strip291Cell9, strip291Cell10, strip291Cell11, strip291Cell14, strip291Cell15]⟩,
    ⟨⟨(583/1680), (73/210)⟩, [strip291Cell8, strip291Cell9, strip291Cell12, strip291Cell13, strip291Cell14, strip291Cell15]⟩]⟩

theorem strip291Box2_checked : strip291Box2.check 15 = true := by decide +kernel

def strip291Box3 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(40081/100000), (56747/50000)⟩, (247/2500), (93253/100000), (36849/100000), (28837/50000), (247/2500), (8159/100000), (1204839759479/1050000000000), ⟨(47583171/100000000), (2415402203/5000000000)⟩, ⟨(1907181076851/10000000000000), (137066828813641/250000000000000)⟩⟩,
   [⟨⟨(97/280), (73/210)⟩, [strip291Cell16, strip291Cell17]⟩]⟩

theorem strip291Box3_checked : strip291Box3.check 15 = true := by decide +kernel

def strip291Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip291Box0, strip291Box0_checked⟩,
   ⟨strip291Box1, strip291Box1_checked⟩,
   ⟨strip291Box2, strip291Box2_checked⟩,
   ⟨strip291Box3, strip291Box3_checked⟩]

end Sharp.Step15.CountPlacement
