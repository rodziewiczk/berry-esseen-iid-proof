module

public import Step15.Cover.Strip285

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip285Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/56), (143/420)⟩, ⟨(-3/4), (-1/2)⟩, strip285From0.certified 0 (by decide +kernel)⟩

def strip285Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From0.certified 1 (by decide +kernel)⟩

def strip285Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/56), (143/420)⟩, ⟨(-1/2), (-1/4)⟩, strip285From0.certified 2 (by decide +kernel)⟩

def strip285Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/56), (143/420)⟩, ⟨(-1/4), 0⟩, strip285From0.certified 3 (by decide +kernel)⟩

def strip285Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(19/56), (571/1680)⟩, ⟨0, (1/16)⟩, strip285From0.certified 4 (by decide +kernel)⟩

def strip285Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(571/1680), (143/420)⟩, ⟨0, (1/16)⟩, strip285From0.certified 5 (by decide +kernel)⟩

def strip285Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(19/56), (163/480)⟩, ⟨(1/16), (3/32)⟩, strip285From0.certified 6 (by decide +kernel)⟩

def strip285Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(163/480), (571/1680)⟩, ⟨(1/16), (3/32)⟩, strip285From0.certified 7 (by decide +kernel)⟩

def strip285Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(19/56), (163/480)⟩, ⟨(3/32), (1/8)⟩, strip285From0.certified 8 (by decide +kernel)⟩

def strip285Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(163/480), (571/1680)⟩, ⟨(3/32), (1/8)⟩, strip285From0.certified 9 (by decide +kernel)⟩

def strip285Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(571/1680), (381/1120)⟩, ⟨(1/16), (3/32)⟩, strip285From0.certified 10 (by decide +kernel)⟩

def strip285Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(381/1120), (143/420)⟩, ⟨(1/16), (3/32)⟩, strip285From0.certified 11 (by decide +kernel)⟩

def strip285Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(571/1680), (381/1120)⟩, ⟨(3/32), (1/8)⟩, strip285From0.certified 12 (by decide +kernel)⟩

def strip285Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(381/1120), (143/420)⟩, ⟨(3/32), (1/8)⟩, strip285From0.certified 13 (by decide +kernel)⟩

def strip285Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(19/56), (163/480)⟩, ⟨(1/8), (5/32)⟩, strip285From0.certified 14 (by decide +kernel)⟩

def strip285Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(163/480), (571/1680)⟩, ⟨(1/8), (5/32)⟩, strip285From0.certified 15 (by decide +kernel)⟩

def strip285Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(19/56), (163/480)⟩, ⟨(5/32), (3/16)⟩, strip285From16.certified 0 (by decide +kernel)⟩

def strip285Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(163/480), (571/1680)⟩, ⟨(5/32), (3/16)⟩, strip285From16.certified 1 (by decide +kernel)⟩

def strip285Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(571/1680), (381/1120)⟩, ⟨(1/8), (5/32)⟩, strip285From16.certified 2 (by decide +kernel)⟩

def strip285Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(381/1120), (2287/6720)⟩, ⟨(1/8), (9/64)⟩, strip285From16.certified 3 (by decide +kernel)⟩

def strip285Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2287/6720), (143/420)⟩, ⟨(1/8), (9/64)⟩, strip285From16.certified 4 (by decide +kernel)⟩

def strip285Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(381/1120), (2287/6720)⟩, ⟨(9/64), (5/32)⟩, strip285From16.certified 5 (by decide +kernel)⟩

def strip285Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(2287/6720), (143/420)⟩, ⟨(9/64), (5/32)⟩, strip285From16.certified 6 (by decide +kernel)⟩

def strip285Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(571/1680), (381/1120)⟩, ⟨(5/32), (3/16)⟩, strip285From16.certified 7 (by decide +kernel)⟩

def strip285Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(381/1120), (2287/6720)⟩, ⟨(5/32), (11/64)⟩, strip285From16.certified 8 (by decide +kernel)⟩

def strip285Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2287/6720), (143/420)⟩, ⟨(5/32), (11/64)⟩, strip285From16.certified 9 (by decide +kernel)⟩

def strip285Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(381/1120), (143/420)⟩, ⟨(-53/64), (-13/16)⟩, strip285From16.certified 10 (by decide +kernel)⟩

def strip285Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(19/56), (143/420)⟩, ⟨(-13/16), (-3/4)⟩, strip285From16.certified 11 (by decide +kernel)⟩

def strip285Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(19/56), (143/420)⟩, ⟨(-3/4), (-1/2)⟩, strip285From16.certified 12 (by decide +kernel)⟩

def strip285Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(19/56), (143/420)⟩, ⟨0, (1/2)⟩, strip285From16.certified 13 (by decide +kernel)⟩

def strip285Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From16.certified 14 (by decide +kernel)⟩

def strip285Box0 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(-156757/100000), (-7727/10000)⟩, (15553/100000), (1793/2000), (43041/100000), (8137/12500), (15553/100000), (3079/25000), (2441350067369/2100000000000), ⟨(295916821/625000000), (4846863119/10000000000)⟩, ⟨(-759779721945083/1000000000000000), (-2286549275867/6250000000000)⟩⟩,
   [⟨⟨(19/56), (143/420)⟩, [strip285Cell0, strip285Cell1]⟩]⟩

theorem strip285Box0_checked : strip285Box0.check 15 = true := by decide +kernel

def strip285Box1 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(-77271/100000), (20041/50000)⟩, (18487/100000), (43859/50000), (45061/100000), (67347/100000), (18487/100000), (1459/10000), (2441350067369/2100000000000), ⟨(295916821/625000000), (486699929/1000000000)⟩, ⟨(-37607790213759/100000000000000), (9753953277089/50000000000000)⟩⟩,
   [⟨⟨(19/56), (163/480)⟩, [strip285Cell2, strip285Cell3, strip285Cell4, strip285Cell6, strip285Cell8, strip285Cell14, strip285Cell16, strip285Cell27, strip285Cell28]⟩,
    ⟨⟨(163/480), (571/1680)⟩, [strip285Cell2, strip285Cell3, strip285Cell4, strip285Cell7, strip285Cell9, strip285Cell15, strip285Cell17, strip285Cell27, strip285Cell28]⟩,
    ⟨⟨(571/1680), (381/1120)⟩, [strip285Cell2, strip285Cell3, strip285Cell5, strip285Cell10, strip285Cell12, strip285Cell18, strip285Cell23, strip285Cell27, strip285Cell28]⟩,
    ⟨⟨(381/1120), (2287/6720)⟩, [strip285Cell2, strip285Cell3, strip285Cell5, strip285Cell11, strip285Cell13, strip285Cell19, strip285Cell21, strip285Cell24, strip285Cell26, strip285Cell27, strip285Cell28]⟩,
    ⟨⟨(2287/6720), (143/420)⟩, [strip285Cell2, strip285Cell3, strip285Cell5, strip285Cell11, strip285Cell13, strip285Cell20, strip285Cell22, strip285Cell25, strip285Cell26, strip285Cell27, strip285Cell28]⟩]⟩

theorem strip285Box1_checked : strip285Box1.check 15 = true := by decide +kernel

def strip285Box2 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(40081/100000), (29549/25000)⟩, (10883/100000), (92697/100000), (19061/50000), (29877/50000), (10883/100000), (1091/12500), (2441350067369/2100000000000), ⟨(295916821/625000000), (2407319503/5000000000)⟩, ⟨(11860642102501/62500000000000), (71133883994147/125000000000000)⟩⟩,
   [⟨⟨(19/56), (143/420)⟩, [strip285Cell29, strip285Cell30]⟩]⟩

theorem strip285Box2_checked : strip285Box2.check 15 = true := by decide +kernel

def strip285Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip285Box0, strip285Box0_checked⟩,
   ⟨strip285Box1, strip285Box1_checked⟩,
   ⟨strip285Box2, strip285Box2_checked⟩]

end Sharp.Step15.CountPlacement
