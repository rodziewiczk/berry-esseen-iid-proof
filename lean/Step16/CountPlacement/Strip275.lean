module

public import Step16.Cover.Strip275

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip275Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(55/168), (65585646320323/200000000000000)⟩, ⟨(1/4), (1/2)⟩, strip275From0.certified 0 (by decide +kernel)⟩

def strip275Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 1 (by decide +kernel)⟩

def strip275Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 2 (by decide +kernel)⟩

def strip275Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/16)⟩, strip275From0.certified 3 (by decide +kernel)⟩

def strip275Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(55/168), (551/1680)⟩, ⟨(1/16), (3/32)⟩, strip275From0.certified 4 (by decide +kernel)⟩

def strip275Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(55/168), (367/1120)⟩, ⟨(3/32), (1/8)⟩, strip275From0.certified 5 (by decide +kernel)⟩

def strip275Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(367/1120), (551/1680)⟩, ⟨(3/32), (7/64)⟩, strip275From0.certified 6 (by decide +kernel)⟩

def strip275Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(367/1120), (2203/6720)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 7 (by decide +kernel)⟩

def strip275Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(2203/6720), (551/1680)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 8 (by decide +kernel)⟩

def strip275Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(551/1680), (23/70)⟩, ⟨(1/16), (3/32)⟩, strip275From0.certified 9 (by decide +kernel)⟩

def strip275Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(551/1680), (1103/3360)⟩, ⟨(3/32), (7/64)⟩, strip275From0.certified 10 (by decide +kernel)⟩

def strip275Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(551/1680), (21/64)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 11 (by decide +kernel)⟩

def strip275Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(21/64), (1103/3360)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 12 (by decide +kernel)⟩

def strip275Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1103/3360), (23/70)⟩, ⟨(3/32), (7/64)⟩, strip275From0.certified 13 (by decide +kernel)⟩

def strip275Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1103/3360), (2207/6720)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 14 (by decide +kernel)⟩

def strip275Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(2207/6720), (23/70)⟩, ⟨(7/64), (1/8)⟩, strip275From0.certified 15 (by decide +kernel)⟩

def strip275Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(55/168), (2201/6720)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 0 (by decide +kernel)⟩

def strip275Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(2201/6720), (367/1120)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 1 (by decide +kernel)⟩

def strip275Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(55/168), (2201/6720)⟩, ⟨(9/64), (5/32)⟩, strip275From16.certified 2 (by decide +kernel)⟩

def strip275Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(2201/6720), (367/1120)⟩, ⟨(9/64), (5/32)⟩, strip275From16.certified 3 (by decide +kernel)⟩

def strip275Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(367/1120), (2203/6720)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 4 (by decide +kernel)⟩

def strip275Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2203/6720), (551/1680)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 5 (by decide +kernel)⟩

def strip275Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(367/1120), (2203/6720)⟩, ⟨(9/64), (5/32)⟩, strip275From16.certified 6 (by decide +kernel)⟩

def strip275Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(2203/6720), (551/1680)⟩, ⟨(9/64), (5/32)⟩, strip275From16.certified 7 (by decide +kernel)⟩

def strip275Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(55/168), (2201/6720)⟩, ⟨(5/32), (11/64)⟩, strip275From16.certified 8 (by decide +kernel)⟩

def strip275Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2201/6720), (367/1120)⟩, ⟨(5/32), (11/64)⟩, strip275From16.certified 9 (by decide +kernel)⟩

def strip275Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(55/168), (367/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip275From16.certified 10 (by decide +kernel)⟩

def strip275Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(367/1120), (2203/6720)⟩, ⟨(5/32), (11/64)⟩, strip275From16.certified 11 (by decide +kernel)⟩

def strip275Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(2203/6720), (551/1680)⟩, ⟨(5/32), (11/64)⟩, strip275From16.certified 12 (by decide +kernel)⟩

def strip275Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(367/1120), (551/1680)⟩, ⟨(-53/64), (-13/16)⟩, strip275From16.certified 13 (by decide +kernel)⟩

def strip275Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(551/1680), (21/64)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 14 (by decide +kernel)⟩

def strip275Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(21/64), (1103/3360)⟩, ⟨(1/8), (9/64)⟩, strip275From16.certified 15 (by decide +kernel)⟩

def strip275Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(551/1680), (21/64)⟩, ⟨(9/64), (5/32)⟩, strip275From32.certified 0 (by decide +kernel)⟩

def strip275Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(21/64), (1103/3360)⟩, ⟨(9/64), (5/32)⟩, strip275From32.certified 1 (by decide +kernel)⟩

def strip275Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(1103/3360), (2207/6720)⟩, ⟨(1/8), (9/64)⟩, strip275From32.certified 2 (by decide +kernel)⟩

def strip275Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2207/6720), (23/70)⟩, ⟨(1/8), (9/64)⟩, strip275From32.certified 3 (by decide +kernel)⟩

def strip275Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(1103/3360), (2207/6720)⟩, ⟨(9/64), (5/32)⟩, strip275From32.certified 4 (by decide +kernel)⟩

def strip275Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(2207/6720), (23/70)⟩, ⟨(9/64), (5/32)⟩, strip275From32.certified 5 (by decide +kernel)⟩

def strip275Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(551/1680), (21/64)⟩, ⟨(5/32), (11/64)⟩, strip275From32.certified 6 (by decide +kernel)⟩

def strip275Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(21/64), (1103/3360)⟩, ⟨(5/32), (11/64)⟩, strip275From32.certified 7 (by decide +kernel)⟩

def strip275Cell40 : CountRectangle :=
  ⟨40, 6, ⟨(551/1680), (1103/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip275From32.certified 8 (by decide +kernel)⟩

def strip275Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(1103/3360), (2207/6720)⟩, ⟨(5/32), (11/64)⟩, strip275From32.certified 9 (by decide +kernel)⟩

def strip275Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(2207/6720), (23/70)⟩, ⟨(5/32), (11/64)⟩, strip275From32.certified 10 (by decide +kernel)⟩

def strip275Cell43 : CountRectangle :=
  ⟨43, 6, ⟨(1103/3360), (23/70)⟩, ⟨(-53/64), (-13/16)⟩, strip275From32.certified 11 (by decide +kernel)⟩

def strip275Cell44 : CountRectangle :=
  ⟨44, 6, ⟨(55/168), (551/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip275From32.certified 12 (by decide +kernel)⟩

def strip275Cell45 : CountRectangle :=
  ⟨45, 6, ⟨(551/1680), (23/70)⟩, ⟨(-13/16), (-3/4)⟩, strip275From32.certified 13 (by decide +kernel)⟩

def strip275Cell46 : CountRectangle :=
  ⟨46, 6, ⟨(55/168), (23/70)⟩, ⟨(-3/4), (-1/2)⟩, strip275From32.certified 14 (by decide +kernel)⟩

def strip275Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/2)⟩, strip275From32.certified 15 (by decide +kernel)⟩

def strip275Cell48 : CountRectangle :=
  ⟨48, 6, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From48.certified 0 (by decide +kernel)⟩

def strip275Box0 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-1949/1250), (-19149/25000)⟩, (14121/100000), (11421/12500), (41001/100000), (15951/25000), (14121/100000), (10729/100000), (416380709741/350000000000), ⟨(586571959/1250000000), (4789967327/10000000000)⟩, ⟨(-9335646320323/12500000000000), (-11232266442891/31250000000000)⟩⟩,
   [⟨⟨(55/168), (65585646320323/200000000000000)⟩, [strip275Cell0, strip275Cell1]⟩,
    ⟨⟨(65585646320323/200000000000000), (23/70)⟩, [strip275Cell1]⟩]⟩

theorem strip275Box0_checked : strip275Box0.check 16 = true := by decide +kernel

def strip275Box1 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-76597/100000), (9139/25000)⟩, (547/3125), (8927/10000), (21711/50000), (2651/4000), (547/3125), (13241/100000), (416380709741/350000000000), ⟨(586571959/1250000000), (4811987583/10000000000)⟩, ⟨(-368583812895051/1000000000000000), (43976754521037/250000000000000)⟩⟩,
   [⟨⟨(55/168), (2201/6720)⟩, [strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell5, strip275Cell16, strip275Cell18, strip275Cell24, strip275Cell26, strip275Cell44, strip275Cell46]⟩,
    ⟨⟨(2201/6720), (367/1120)⟩, [strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell5, strip275Cell17, strip275Cell19, strip275Cell25, strip275Cell26, strip275Cell44, strip275Cell46]⟩,
    ⟨⟨(367/1120), (2203/6720)⟩, [strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell6, strip275Cell7, strip275Cell20, strip275Cell22, strip275Cell27, strip275Cell29, strip275Cell44, strip275Cell46]⟩,
    ⟨⟨(2203/6720), (551/1680)⟩, [strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell6, strip275Cell8, strip275Cell21, strip275Cell23, strip275Cell28, strip275Cell29, strip275Cell44, strip275Cell46]⟩,
    ⟨⟨(551/1680), (21/64)⟩, [strip275Cell2, strip275Cell3, strip275Cell9, strip275Cell10, strip275Cell11, strip275Cell30, strip275Cell32, strip275Cell38, strip275Cell40, strip275Cell45, strip275Cell46]⟩,
    ⟨⟨(21/64), (1103/3360)⟩, [strip275Cell2, strip275Cell3, strip275Cell9, strip275Cell10, strip275Cell12, strip275Cell31, strip275Cell33, strip275Cell39, strip275Cell40, strip275Cell45, strip275Cell46]⟩,
    ⟨⟨(1103/3360), (2207/6720)⟩, [strip275Cell2, strip275Cell3, strip275Cell9, strip275Cell13, strip275Cell14, strip275Cell34, strip275Cell36, strip275Cell41, strip275Cell43, strip275Cell45, strip275Cell46]⟩,
    ⟨⟨(2207/6720), (23/70)⟩, [strip275Cell2, strip275Cell3, strip275Cell9, strip275Cell13, strip275Cell15, strip275Cell35, strip275Cell37, strip275Cell42, strip275Cell43, strip275Cell45, strip275Cell46]⟩]⟩

theorem strip275Box1_checked : strip275Box1.check 16 = true := by decide +kernel

def strip275Box2 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(7311/20000), (118083/100000)⟩, (5403/50000), (2333/2500), (1499/4000), (15063/25000), (5403/50000), (1039/12500), (416380709741/350000000000), ⟨(586571959/1250000000), (953658209/2000000000)⟩, ⟨(4288427592249/25000000000000), (112610822293347/200000000000000)⟩⟩,
   [⟨⟨(55/168), (23/70)⟩, [strip275Cell47, strip275Cell48]⟩]⟩

theorem strip275Box2_checked : strip275Box2.check 16 = true := by decide +kernel

def strip275Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip275Box0, strip275Box0_checked⟩,
   ⟨strip275Box1, strip275Box1_checked⟩,
   ⟨strip275Box2, strip275Box2_checked⟩]

end Sharp.Step16.CountPlacement
