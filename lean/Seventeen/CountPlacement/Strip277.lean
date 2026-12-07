module

public import Seventeen.Cover.Strip277

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip277Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 0 (by decide +kernel)⟩

def strip277Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/16)⟩, strip277From0.certified 1 (by decide +kernel)⟩

def strip277Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(277/840), (37/112)⟩, ⟨(1/16), (3/32)⟩, strip277From0.certified 2 (by decide +kernel)⟩

def strip277Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(277/840), (1109/3360)⟩, ⟨(3/32), (7/64)⟩, strip277From0.certified 3 (by decide +kernel)⟩

def strip277Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(277/840), (739/2240)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 4 (by decide +kernel)⟩

def strip277Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(739/2240), (1109/3360)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 5 (by decide +kernel)⟩

def strip277Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(1109/3360), (37/112)⟩, ⟨(3/32), (7/64)⟩, strip277From0.certified 6 (by decide +kernel)⟩

def strip277Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1109/3360), (317/960)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 7 (by decide +kernel)⟩

def strip277Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(317/960), (37/112)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 8 (by decide +kernel)⟩

def strip277Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(37/112), (139/420)⟩, ⟨(1/16), (3/32)⟩, strip277From0.certified 9 (by decide +kernel)⟩

def strip277Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(37/112), (1111/3360)⟩, ⟨(3/32), (7/64)⟩, strip277From0.certified 10 (by decide +kernel)⟩

def strip277Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(37/112), (2221/6720)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 11 (by decide +kernel)⟩

def strip277Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(2221/6720), (1111/3360)⟩, ⟨(7/64), (1/8)⟩, strip277From0.certified 12 (by decide +kernel)⟩

def strip277Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1111/3360), (139/420)⟩, ⟨(3/32), (1/8)⟩, strip277From0.certified 13 (by decide +kernel)⟩

def strip277Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(277/840), (739/2240)⟩, ⟨(1/8), (9/64)⟩, strip277From0.certified 14 (by decide +kernel)⟩

def strip277Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(739/2240), (1109/3360)⟩, ⟨(1/8), (9/64)⟩, strip277From0.certified 15 (by decide +kernel)⟩

def strip277Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(277/840), (739/2240)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 0 (by decide +kernel)⟩

def strip277Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(739/2240), (1109/3360)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 1 (by decide +kernel)⟩

def strip277Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1109/3360), (317/960)⟩, ⟨(1/8), (9/64)⟩, strip277From16.certified 2 (by decide +kernel)⟩

def strip277Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(317/960), (37/112)⟩, ⟨(1/8), (9/64)⟩, strip277From16.certified 3 (by decide +kernel)⟩

def strip277Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1109/3360), (317/960)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 4 (by decide +kernel)⟩

def strip277Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(317/960), (37/112)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 5 (by decide +kernel)⟩

def strip277Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(277/840), (4433/13440)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 6 (by decide +kernel)⟩

def strip277Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(4433/13440), (739/2240)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 7 (by decide +kernel)⟩

def strip277Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(739/2240), (887/2688)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 8 (by decide +kernel)⟩

def strip277Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(887/2688), (1109/3360)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 9 (by decide +kernel)⟩

def strip277Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(277/840), (1109/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip277From16.certified 10 (by decide +kernel)⟩

def strip277Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(1109/3360), (1479/4480)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 11 (by decide +kernel)⟩

def strip277Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(1479/4480), (317/960)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 12 (by decide +kernel)⟩

def strip277Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(317/960), (4439/13440)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 13 (by decide +kernel)⟩

def strip277Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(4439/13440), (37/112)⟩, ⟨(5/32), (11/64)⟩, strip277From16.certified 14 (by decide +kernel)⟩

def strip277Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(1109/3360), (37/112)⟩, ⟨(-53/64), (-13/16)⟩, strip277From16.certified 15 (by decide +kernel)⟩

def strip277Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(37/112), (2221/6720)⟩, ⟨(1/8), (9/64)⟩, strip277From32.certified 0 (by decide +kernel)⟩

def strip277Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(2221/6720), (1111/3360)⟩, ⟨(1/8), (9/64)⟩, strip277From32.certified 1 (by decide +kernel)⟩

def strip277Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(37/112), (2221/6720)⟩, ⟨(9/64), (5/32)⟩, strip277From32.certified 2 (by decide +kernel)⟩

def strip277Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2221/6720), (1111/3360)⟩, ⟨(9/64), (5/32)⟩, strip277From32.certified 3 (by decide +kernel)⟩

def strip277Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(1111/3360), (741/2240)⟩, ⟨(1/8), (9/64)⟩, strip277From32.certified 4 (by decide +kernel)⟩

def strip277Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(741/2240), (139/420)⟩, ⟨(1/8), (9/64)⟩, strip277From32.certified 5 (by decide +kernel)⟩

def strip277Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(1111/3360), (741/2240)⟩, ⟨(9/64), (5/32)⟩, strip277From32.certified 6 (by decide +kernel)⟩

def strip277Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(741/2240), (139/420)⟩, ⟨(9/64), (5/32)⟩, strip277From32.certified 7 (by decide +kernel)⟩

def strip277Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(37/112), (4441/13440)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 8 (by decide +kernel)⟩

def strip277Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(4441/13440), (2221/6720)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 9 (by decide +kernel)⟩

def strip277Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(2221/6720), (1481/4480)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 10 (by decide +kernel)⟩

def strip277Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(1481/4480), (1111/3360)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 11 (by decide +kernel)⟩

def strip277Cell44 : CountRectangle :=
  ⟨44, 6, ⟨(37/112), (1111/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip277From32.certified 12 (by decide +kernel)⟩

def strip277Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(1111/3360), (127/384)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 13 (by decide +kernel)⟩

def strip277Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(127/384), (741/2240)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 14 (by decide +kernel)⟩

def strip277Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(741/2240), (4447/13440)⟩, ⟨(5/32), (11/64)⟩, strip277From32.certified 15 (by decide +kernel)⟩

def strip277Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(4447/13440), (139/420)⟩, ⟨(5/32), (11/64)⟩, strip277From48.certified 0 (by decide +kernel)⟩

def strip277Cell49 : CountRectangle :=
  ⟨49, 6, ⟨(1111/3360), (139/420)⟩, ⟨(-53/64), (-13/16)⟩, strip277From48.certified 1 (by decide +kernel)⟩

def strip277Cell50 : CountRectangle :=
  ⟨50, 6, ⟨(277/840), (37/112)⟩, ⟨(-13/16), (-3/4)⟩, strip277From48.certified 2 (by decide +kernel)⟩

def strip277Cell51 : CountRectangle :=
  ⟨51, 6, ⟨(37/112), (139/420)⟩, ⟨(-13/16), (-3/4)⟩, strip277From48.certified 3 (by decide +kernel)⟩

def strip277Cell52 : CountRectangle :=
  ⟨52, 6, ⟨(277/840), (139/420)⟩, ⟨(-3/4), (-1/2)⟩, strip277From48.certified 4 (by decide +kernel)⟩

def strip277Cell53 : CountRectangle :=
  ⟨53, 6, ⟨(277/840), (1122094212718631/3400000000000000)⟩, ⟨(-13/16), (-3/4)⟩, strip277From48.certified 5 (by decide +kernel)⟩

def strip277Cell54 : CountRectangle :=
  ⟨54, 6, ⟨(277/840), (139/420)⟩, ⟨(-3/4), (-1/2)⟩, strip277From48.certified 6 (by decide +kernel)⟩

def strip277Cell55 : CountRectangle :=
  ⟨55, 6, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From48.certified 7 (by decide +kernel)⟩

def strip277Cell56 : CountRectangle :=
  ⟨56, 6, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From48.certified 8 (by decide +kernel)⟩

def strip277Cell57 : CountRectangle :=
  ⟨57, 6, ⟨(277/840), (139/420)⟩, ⟨0, (1/2)⟩, strip277From48.certified 9 (by decide +kernel)⟩

def strip277Box0 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-44973/25000), (-18711/25000)⟩, (16879/100000), (9031/10000), (43011/100000), (65501/100000), (16879/100000), (6431/50000), (20720593169/17500000000), ⟨(470126569/1000000000), (1202475899/2500000000)⟩, ⟨(-54078948605727/62500000000000), (-8796538232559/25000000000000)⟩⟩,
   [⟨⟨(277/840), (4433/13440)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell4, strip277Cell14, strip277Cell16, strip277Cell22, strip277Cell26, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(4433/13440), (739/2240)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell4, strip277Cell14, strip277Cell16, strip277Cell23, strip277Cell26, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(739/2240), (887/2688)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell5, strip277Cell15, strip277Cell17, strip277Cell24, strip277Cell26, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(887/2688), (1109/3360)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell5, strip277Cell15, strip277Cell17, strip277Cell25, strip277Cell26, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(1109/3360), (1479/4480)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell6, strip277Cell7, strip277Cell18, strip277Cell20, strip277Cell27, strip277Cell31, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(1479/4480), (317/960)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell6, strip277Cell7, strip277Cell18, strip277Cell20, strip277Cell28, strip277Cell31, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(317/960), (4439/13440)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell6, strip277Cell8, strip277Cell19, strip277Cell21, strip277Cell29, strip277Cell31, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(4439/13440), (37/112)⟩, [strip277Cell0, strip277Cell1, strip277Cell2, strip277Cell6, strip277Cell8, strip277Cell19, strip277Cell21, strip277Cell30, strip277Cell31, strip277Cell50, strip277Cell52]⟩,
    ⟨⟨(37/112), (4441/13440)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell10, strip277Cell11, strip277Cell32, strip277Cell34, strip277Cell40, strip277Cell44, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(4441/13440), (2221/6720)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell10, strip277Cell11, strip277Cell32, strip277Cell34, strip277Cell41, strip277Cell44, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(2221/6720), (1481/4480)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell10, strip277Cell12, strip277Cell33, strip277Cell35, strip277Cell42, strip277Cell44, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(1481/4480), (1111/3360)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell10, strip277Cell12, strip277Cell33, strip277Cell35, strip277Cell43, strip277Cell44, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(1111/3360), (127/384)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell13, strip277Cell36, strip277Cell38, strip277Cell45, strip277Cell49, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(127/384), (741/2240)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell13, strip277Cell36, strip277Cell38, strip277Cell46, strip277Cell49, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(741/2240), (4447/13440)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell13, strip277Cell37, strip277Cell39, strip277Cell47, strip277Cell49, strip277Cell51, strip277Cell52]⟩,
    ⟨⟨(4447/13440), (139/420)⟩, [strip277Cell0, strip277Cell1, strip277Cell9, strip277Cell13, strip277Cell37, strip277Cell39, strip277Cell48, strip277Cell49, strip277Cell51, strip277Cell52]⟩]⟩

theorem strip277Box0_checked : strip277Box0.check 17 = true := by decide +kernel

def strip277Box1 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-14969/20000), (4499/12500)⟩, (3583/20000), (89641/100000), (21341/50000), (16261/25000), (3583/20000), (13627/100000), (20720593169/17500000000), ⟨(470126569/1000000000), (4816234399/10000000000)⟩, ⟨(-72094212718631/200000000000000), (21668238561101/125000000000000)⟩⟩,
   [⟨⟨(277/840), (1122094212718631/3400000000000000)⟩, [strip277Cell53, strip277Cell54, strip277Cell55]⟩,
    ⟨⟨(1122094212718631/3400000000000000), (139/420)⟩, [strip277Cell54, strip277Cell55]⟩]⟩

theorem strip277Box1_checked : strip277Box1.check 17 = true := by decide +kernel

def strip277Box2 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(35991/100000), (11987/10000)⟩, (10873/100000), (93781/100000), (1889/5000), (12027/20000), (10873/100000), (1049/12500), (20720593169/17500000000), ⟨(470126569/1000000000), (4773036611/10000000000)⟩, ⟨(16920325344879/100000000000000), (57214389856057/100000000000000)⟩⟩,
   [⟨⟨(277/840), (139/420)⟩, [strip277Cell56, strip277Cell57]⟩]⟩

theorem strip277Box2_checked : strip277Box2.check 17 = true := by decide +kernel

def strip277Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip277Box0, strip277Box0_checked⟩,
   ⟨strip277Box1, strip277Box1_checked⟩,
   ⟨strip277Box2, strip277Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
