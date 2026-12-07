module

public import Step16.Cover.Strip274

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip274Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(137/420), (55/168)⟩, ⟨(1/4), (1/2)⟩, strip274From0.certified 0 (by decide +kernel)⟩

def strip274Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 1 (by decide +kernel)⟩

def strip274Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 2 (by decide +kernel)⟩

def strip274Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/16)⟩, strip274From0.certified 3 (by decide +kernel)⟩

def strip274Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(137/420), (183/560)⟩, ⟨(1/16), (3/32)⟩, strip274From0.certified 4 (by decide +kernel)⟩

def strip274Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(137/420), (1097/3360)⟩, ⟨(3/32), (1/8)⟩, strip274From0.certified 5 (by decide +kernel)⟩

def strip274Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(1097/3360), (183/560)⟩, ⟨(3/32), (1/8)⟩, strip274From0.certified 6 (by decide +kernel)⟩

def strip274Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(183/560), (157/480)⟩, ⟨(1/16), (3/32)⟩, strip274From0.certified 7 (by decide +kernel)⟩

def strip274Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(157/480), (55/168)⟩, ⟨(1/16), (3/32)⟩, strip274From0.certified 8 (by decide +kernel)⟩

def strip274Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(183/560), (157/480)⟩, ⟨(3/32), (1/8)⟩, strip274From0.certified 9 (by decide +kernel)⟩

def strip274Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(157/480), (55/168)⟩, ⟨(3/32), (1/8)⟩, strip274From0.certified 10 (by decide +kernel)⟩

def strip274Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(137/420), (1097/3360)⟩, ⟨(1/8), (5/32)⟩, strip274From0.certified 11 (by decide +kernel)⟩

def strip274Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1097/3360), (183/560)⟩, ⟨(1/8), (5/32)⟩, strip274From0.certified 12 (by decide +kernel)⟩

def strip274Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(137/420), (1097/3360)⟩, ⟨(5/32), (3/16)⟩, strip274From0.certified 13 (by decide +kernel)⟩

def strip274Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1097/3360), (183/560)⟩, ⟨(5/32), (3/16)⟩, strip274From0.certified 14 (by decide +kernel)⟩

def strip274Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(183/560), (2197/6720)⟩, ⟨(1/8), (9/64)⟩, strip274From0.certified 15 (by decide +kernel)⟩

def strip274Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2197/6720), (157/480)⟩, ⟨(1/8), (9/64)⟩, strip274From16.certified 0 (by decide +kernel)⟩

def strip274Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(183/560), (2197/6720)⟩, ⟨(9/64), (5/32)⟩, strip274From16.certified 1 (by decide +kernel)⟩

def strip274Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(2197/6720), (157/480)⟩, ⟨(9/64), (5/32)⟩, strip274From16.certified 2 (by decide +kernel)⟩

def strip274Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(157/480), (733/2240)⟩, ⟨(1/8), (9/64)⟩, strip274From16.certified 3 (by decide +kernel)⟩

def strip274Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(733/2240), (55/168)⟩, ⟨(1/8), (9/64)⟩, strip274From16.certified 4 (by decide +kernel)⟩

def strip274Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(157/480), (733/2240)⟩, ⟨(9/64), (5/32)⟩, strip274From16.certified 5 (by decide +kernel)⟩

def strip274Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(733/2240), (55/168)⟩, ⟨(9/64), (5/32)⟩, strip274From16.certified 6 (by decide +kernel)⟩

def strip274Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(183/560), (2197/6720)⟩, ⟨(5/32), (11/64)⟩, strip274From16.certified 7 (by decide +kernel)⟩

def strip274Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(2197/6720), (157/480)⟩, ⟨(5/32), (11/64)⟩, strip274From16.certified 8 (by decide +kernel)⟩

def strip274Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(183/560), (157/480)⟩, ⟨(-53/64), (-13/16)⟩, strip274From16.certified 9 (by decide +kernel)⟩

def strip274Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(157/480), (733/2240)⟩, ⟨(5/32), (11/64)⟩, strip274From16.certified 10 (by decide +kernel)⟩

def strip274Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(733/2240), (55/168)⟩, ⟨(5/32), (11/64)⟩, strip274From16.certified 11 (by decide +kernel)⟩

def strip274Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(157/480), (55/168)⟩, ⟨(-53/64), (-13/16)⟩, strip274From16.certified 12 (by decide +kernel)⟩

def strip274Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(137/420), (183/560)⟩, ⟨(-13/16), (-3/4)⟩, strip274From16.certified 13 (by decide +kernel)⟩

def strip274Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(183/560), (55/168)⟩, ⟨(-13/16), (-3/4)⟩, strip274From16.certified 14 (by decide +kernel)⟩

def strip274Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(137/420), (55/168)⟩, ⟨(-3/4), (-1/2)⟩, strip274From16.certified 15 (by decide +kernel)⟩

def strip274Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/2)⟩, strip274From32.certified 0 (by decide +kernel)⟩

def strip274Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From32.certified 1 (by decide +kernel)⟩

def strip274Box0 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-1949/1250), (-3839/5000)⟩, (14311/100000), (3651/4000), (2063/5000), (64197/100000), (14311/100000), (10817/100000), (667805993419/560000000000), ⟨(2344089639/5000000000), (957386107/2000000000)⟩, ⟨(-1865945522543/2500000000000), (-8998960124121/25000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell0, strip274Cell1]⟩]⟩

theorem strip274Box0_checked : strip274Box0.check 16 = true := by decide +kernel

def strip274Box1 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-76781/100000), (36433/100000)⟩, (4419/25000), (89189/100000), (21813/50000), (33307/50000), (4419/25000), (13327/100000), (667805993419/560000000000), ⟨(2344089639/5000000000), (192353909/400000000)⟩, ⟨(-14769125486929/40000000000000), (7008029966597/40000000000000)⟩⟩,
   [⟨⟨(137/420), (1097/3360)⟩, [strip274Cell2, strip274Cell3, strip274Cell4, strip274Cell5, strip274Cell11, strip274Cell13, strip274Cell29, strip274Cell31]⟩,
    ⟨⟨(1097/3360), (183/560)⟩, [strip274Cell2, strip274Cell3, strip274Cell4, strip274Cell6, strip274Cell12, strip274Cell14, strip274Cell29, strip274Cell31]⟩,
    ⟨⟨(183/560), (2197/6720)⟩, [strip274Cell2, strip274Cell3, strip274Cell7, strip274Cell9, strip274Cell15, strip274Cell17, strip274Cell23, strip274Cell25, strip274Cell30, strip274Cell31]⟩,
    ⟨⟨(2197/6720), (157/480)⟩, [strip274Cell2, strip274Cell3, strip274Cell7, strip274Cell9, strip274Cell16, strip274Cell18, strip274Cell24, strip274Cell25, strip274Cell30, strip274Cell31]⟩,
    ⟨⟨(157/480), (733/2240)⟩, [strip274Cell2, strip274Cell3, strip274Cell8, strip274Cell10, strip274Cell19, strip274Cell21, strip274Cell26, strip274Cell28, strip274Cell30, strip274Cell31]⟩,
    ⟨⟨(733/2240), (55/168)⟩, [strip274Cell2, strip274Cell3, strip274Cell8, strip274Cell10, strip274Cell20, strip274Cell22, strip274Cell27, strip274Cell28, strip274Cell30, strip274Cell31]⟩]⟩

theorem strip274Box1_checked : strip274Box1.check 16 = true := by decide +kernel

def strip274Box2 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(2277/6250), (29673/25000)⟩, (10941/100000), (93257/100000), (1883/5000), (30277/50000), (10941/100000), (8363/100000), (667805993419/560000000000), ⟨(2344089639/5000000000), (4764879741/10000000000)⟩, ⟨(5337492108003/31250000000000), (141388276554693/250000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell32, strip274Cell33]⟩]⟩

theorem strip274Box2_checked : strip274Box2.check 16 = true := by decide +kernel

def strip274Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip274Box0, strip274Box0_checked⟩,
   ⟨strip274Box1, strip274Box1_checked⟩,
   ⟨strip274Box2, strip274Box2_checked⟩]

end Sharp.Step16.CountPlacement
